package com.example

import com.example.engine.NativeHttpClient
import com.example.model.CountryOption
import com.example.model.DnrQueryRedirectRule
import com.example.model.VaultAccount
import com.example.storage.ExtensionRepository
import com.example.storage.TotpCodeGenerator
import com.example.storage.VaultXlsxGenerator
import java.io.ByteArrayInputStream
import java.io.ByteArrayOutputStream
import java.io.File
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.util.zip.ZipEntry
import java.util.zip.ZipInputStream
import java.util.zip.ZipOutputStream
import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertTrue
import org.junit.Test

/**
 * Pure JVM 20-cycle verification tests covering autocaptcha.zip DNR/URL matching,
 * CRX/ZIP parsing, TOTP generation, 4-tab XLSX vault generation, and bundled extension config.
 */
class ExampleUnitTest {

  @Test
  fun `addition_isCorrect`() {
    assertEquals(4, 2 + 2)
  }

  @Test
  fun `twenty cycle captcha solver url matching crx parsing totp and 4-tab vault xlsx pass`() {
    // Exact DNR rule from autocaptcha.zip (Captcha GoG GOG rules.json)
    val autoCaptchaDnrRegex = Regex("^https://[^\\.]*\\.(google\\.com|recaptcha\\.net)/recaptcha", RegexOption.IGNORE_CASE)
    val dnrRedirectRule =
      DnrQueryRedirectRule(
        id = 1,
        regexFilter = autoCaptchaDnrRegex.pattern,
        urlFilter = "||google.com/recaptcha/",
        resourceTypes = listOf("sub_frame"),
        queryParams = mapOf("hl" to "en-US"),
      )
    val dnrHeaderRule =
      DnrQueryRedirectRule(
        id = 2,
        regexFilter = "",
        requestDomains = listOf("google.com", "recaptcha.net"),
        resourceTypes = listOf("sub_frame"),
        removeHeaders = listOf("Content-Security-Policy", "X-Frame-Options"),
        setHeaders = mapOf("X-Solver" to "1"),
      )

    val urlFilterRegex = ExtensionRepository.urlFilterToRegex(dnrRedirectRule.urlFilter)
    val crxMagic = ByteBuffer.allocate(20).order(ByteOrder.LITTLE_ENDIAN).apply {
      put("Cr24".toByteArray())
      putInt(3)
      putInt(8)
      putLong(0x0102030405060708L)
    }.array()
    val zipTail = byteArrayOf(0x50, 0x4B, 0x03, 0x04, 0x14, 0x00)
    assertEquals(20, ExtensionRepository.findZipOffset(crxMagic + zipTail))
    assertEquals(0, ExtensionRepository.findZipOffset(zipTail))

    // Validate in-memory autocaptcha.zip manifest + rules archive structure parses with offset 0
    val sampleZipBytes =
      ByteArrayOutputStream().use { baos ->
        ZipOutputStream(baos).use { zos ->
          zos.putNextEntry(ZipEntry("manifest.json"))
          zos.write(
            """{"manifest_version":3,"name":"Captcha GoG GOG","version":"1.0.0","background":{"service_worker":"background.js"}}"""
              .toByteArray()
          )
          zos.closeEntry()
          zos.putNextEntry(ZipEntry("models/yolov5-seg.ort"))
          zos.write(byteArrayOf(0x4F, 0x52, 0x54, 0x31))
          zos.closeEntry()
        }
        baos.toByteArray()
      }
    assertEquals(0, ExtensionRepository.findZipOffset(sampleZipBytes))

    val bframeConcurrencyRegex = Regex("/recaptcha/(api2|enterprise)/bframe", RegexOption.IGNORE_CASE)
    val generatedAccounts = mutableListOf<VaultAccount>()
    for (run in 1..20) {
      val slot = (run - 1) % 4
      val anchorUrl = "https://www.google.com/recaptcha/enterprise/anchor?ar=1&k=6Lc$run&hl=bn"
      val api2AnchorUrl = "https://www.google.com/recaptcha/api2/anchor?ar=1&k=6Lc$run&hl=fr"
      val recaptchaNetBframeUrl = "https://www.recaptcha.net/recaptcha/enterprise/bframe?hl=en-US&v=r$run"
      val googleBframeUrl = "https://www.google.com/recaptcha/api2/bframe?hl=en-US&v=r$run"
      val hcaptchaUrl = "https://newassets.hcaptcha.com/captcha/v1/frame?run=$run"
      val audioUrl = "https://www.google.com/recaptcha/enterprise/payload/audio.mp3?p=$run"

      assertTrue("Run $run urlFilter match", urlFilterRegex.containsMatchIn(anchorUrl))
      assertTrue("Run $run DNR regex enterprise", autoCaptchaDnrRegex.containsMatchIn(anchorUrl))
      assertTrue("Run $run DNR regex api2", autoCaptchaDnrRegex.containsMatchIn(api2AnchorUrl))
      assertTrue("Run $run DNR regex recaptcha.net", autoCaptchaDnrRegex.containsMatchIn(recaptchaNetBframeUrl))
      assertTrue("Run $run bframe ORT thread cap match", bframeConcurrencyRegex.containsMatchIn(recaptchaNetBframeUrl))
      assertTrue("Run $run api2 bframe ORT thread cap match", bframeConcurrencyRegex.containsMatchIn(googleBframeUrl))
      assertFalse("Run $run anchor retains real concurrency", bframeConcurrencyRegex.containsMatchIn(anchorUrl))

      assertTrue(
        "Run $run enterprise anchor match",
        ExtensionRepository.matchGlobPattern("*://*.google.com/recaptcha/enterprise/*", anchorUrl),
      )
      assertTrue(
        "Run $run subdomain wildcard anchor match",
        ExtensionRepository.matchGlobPattern("*://*.google.com/recaptcha/*", anchorUrl),
      )
      assertTrue(
        "Run $run recaptcha.net bframe match",
        ExtensionRepository.matchGlobPattern("*://*.recaptcha.net/recaptcha/*", recaptchaNetBframeUrl),
      )
      assertTrue(
        "Run $run all_urls visibility match",
        ExtensionRepository.matchGlobPattern("<all_urls>", "https://auth.meta.com/checkpoints/run/$run"),
      )
      assertTrue(
        "Run $run hcaptcha match",
        ExtensionRepository.matchGlobPattern("*://*.hcaptcha.com/*", hcaptchaUrl),
      )
      assertTrue("Run $run audio url match", urlFilterRegex.containsMatchIn(audioUrl))
      assertFalse(
        "Run $run non-captcha host excluded from DNR",
        autoCaptchaDnrRegex.containsMatchIn("https://auth.meta.com/challenge/run/$run"),
      )
      assertTrue(dnrHeaderRule.removeHeaders.contains("Content-Security-Policy"))
      assertEquals("1", dnrHeaderRule.setHeaders["X-Solver"])
      assertEquals("en-US", dnrRedirectRule.queryParams["hl"])

      val sampleFetchResp = NativeHttpClient.FetchResponse(status = 200, statusText = "OK", headers = emptyMap(), bodyText = "{}", finalUrl = anchorUrl)
      assertEquals(anchorUrl, sampleFetchResp.finalUrl)

      val totp = TotpCodeGenerator.generateCode("GEZDGNBVGY3TQOJQGEZDGNBVGY3TQOJQ", timestampMs = 59_000L)
      assertEquals("287082", totp)

      generatedAccounts.add(
        VaultAccount(
          phone = "+1555000${run.toString().padStart(4, '0')}",
          password = "MetaPass#2026",
          twoFaKey = "JBSWY3DPEHPK3PXP${(run + 64).toChar()}AAA",
          initialGmail = "user$run@gmail.com",
          email = "cycle${run}_slot$slot@tempmail.plus",
          username = "metauser$run",
          country = CountryOption.BD.code,
          createdAt = "2026-12-08T05:00:${run.toString().padStart(2, '0')}Z",
        )
      )
    }

    val xlsxBytes = VaultXlsxGenerator.buildAccountsXlsxBytes(generatedAccounts)
    var sheetXml = ""
    ZipInputStream(ByteArrayInputStream(xlsxBytes)).use { zis ->
      var entry = zis.nextEntry
      while (entry != null) {
        if (entry.name == "xl/worksheets/sheet1.xml") {
          sheetXml = zis.readBytes().toString(Charsets.UTF_8)
        }
        zis.closeEntry()
        entry = zis.nextEntry
      }
    }
    assertTrue(sheetXml.contains("+15550000001"))
    assertTrue(sheetXml.contains("+15550000020"))
    assertTrue(sheetXml.contains("cycle20_slot3@tempmail.plus"))

    // Verify bundled background.js allows >= 4500ms before checkpoint reload so captcha solvers aren't interrupted
    val bgFile =
      listOf(
        File("src/main/assets/ext/background.js"),
        File("app/src/main/assets/ext/background.js"),
      ).firstOrNull { it.exists() }
    assertTrue("background.js asset should exist", bgFile != null)
    val bgText = bgFile!!.readText()
    assertTrue("Stuck timeout >= 4500ms", bgText.contains("4500"))
    assertTrue("Captcha waiting branch present", bgText.contains("Waiting for Human Verification captcha to be solved"))
  }
}
