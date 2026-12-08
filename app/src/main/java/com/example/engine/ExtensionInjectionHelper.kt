package com.example.engine

import android.annotation.SuppressLint
import android.content.Context
import android.net.Uri
import android.os.Build
import android.util.Base64
import android.view.View
import android.webkit.ConsoleMessage
import android.webkit.CookieManager
import android.webkit.JavascriptInterface
import android.webkit.RenderProcessGoneDetail
import android.webkit.WebChromeClient
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.FrameLayout
import androidx.webkit.ProfileStore
import androidx.webkit.WebViewCompat
import androidx.webkit.WebViewFeature
import com.example.model.InstalledExtension
import com.example.storage.ExtensionRepository
import java.io.ByteArrayInputStream
import java.io.File
import java.lang.ref.WeakReference
import java.util.Locale
import java.util.UUID
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.ConcurrentLinkedQueue
import java.util.concurrent.Semaphore
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.launch
import okhttp3.Cookie
import okhttp3.CookieJar
import okhttp3.HttpUrl
import okhttp3.Request
import org.json.JSONArray
import org.json.JSONObject

class ExtensionInjectionHelper(
  private val context: Context,
  private val extensionRepo: ExtensionRepository,
) {
  private val scope = CoroutineScope(SupervisorJob() + Dispatchers.IO)
  private val extStorageDir = File(context.filesDir, "user_ext_storage").apply { mkdirs() }
  private val extStores = ConcurrentHashMap<String, ConcurrentHashMap<String, String>>()
  private val sessionStores = ConcurrentHashMap<String, ConcurrentHashMap<String, String>>()
  private val fetchSemaphore = Semaphore(4)

  private val bgContainer = FrameLayout(context)
  private val bgWebViews = ConcurrentHashMap<String, WebView>()
  private val bgReadyFlags = ConcurrentHashMap<String, Boolean>()
  private val pendingBgMessages = ConcurrentHashMap<String, ConcurrentLinkedQueue<PendingBgMessage>>()
  private val offscreenWebViews = ConcurrentHashMap<String, WebView>()
  private val offscreenReadyFlags = ConcurrentHashMap<String, Boolean>()
  private val offscreenUrls = ConcurrentHashMap<String, String>()
  private val pendingOffscreenMessages = ConcurrentHashMap<String, ConcurrentLinkedQueue<PendingBgMessage>>()

  private val pageWebViewRefs = arrayOfNulls<WeakReference<WebView>>(4)
  private val pageUrlRefs = Array(4) { "about:blank" }
  private val slotUserAgents = Array(4) { "" }
  @Volatile private var activeSlotIndex: Int = 0
  private var activePopupRef: WeakReference<Pair<String, WebView>>? = null

  private val webRequestEnabledExts = ConcurrentHashMap<String, Boolean>()

  private data class PendingBgMessage(
    val slotIndex: Int,
    val reqId: String,
    val msgJson: String,
    val senderUrl: String = "",
    val frameId: Int = 0,
    val senderCtx: String = "page",
  )

  private data class PendingDispatch(
    val extId: String,
    val slotIndex: Int,
    val remaining: AtomicInteger,
    val deferToOffscreen: Boolean = false,
    val deferredMsg: PendingBgMessage? = null,
    val createdAtMs: Long = System.currentTimeMillis(),
    val resolved: AtomicBoolean = AtomicBoolean(false),
  )

  private data class ActivePort(
    val extId: String,
    val portId: String,
    val initiatorCtx: String,
    val initiatorSlot: Int,
    val targetCtx: String,
    val targetSlot: Int,
  )

  private val pendingDispatches = ConcurrentHashMap<String, PendingDispatch>()
  private val resolvedPageReplies = ConcurrentHashMap<String, String>()
  private val resolvedTabReplies = ConcurrentHashMap<String, Pair<String, WebView?>>()
  private val activePorts = ConcurrentHashMap<String, ActivePort>()

  private val solverLeaseMutex = Any()
  private val activeSolverSlot = AtomicInteger(-1)
  private val solverLeaseUntilMs = AtomicLong(0L)
  private val solverWaitQueue = ConcurrentLinkedQueue<Int>()

  var onExtensionLog: ((slotIndex: Int, message: String) -> Unit)? = null

  fun getBackgroundContainer(): FrameLayout = bgContainer

  fun hasWebRequestListeners(): Boolean = webRequestEnabledExts.isNotEmpty()

  fun tryAcquireSolverLease(slotIndex: Int, leaseMs: Int = 18_000): Boolean {
    if (slotIndex !in 0..3) return true
    val now = System.currentTimeMillis()
    val clampedLease = leaseMs.coerceIn(3_000, 30_000).toLong()
    synchronized(solverLeaseMutex) {
      val curSlot = activeSolverSlot.get()
      if (curSlot != -1 && now > solverLeaseUntilMs.get()) {
        activeSolverSlot.set(-1)
        solverWaitQueue.remove(curSlot)
      }
      val active = activeSolverSlot.get()
      if (active == slotIndex) {
        solverLeaseUntilMs.set(now + clampedLease)
        solverWaitQueue.remove(slotIndex)
        return true
      }
      if (active == -1) {
        val nextInQueue = solverWaitQueue.peek()
        if (nextInQueue == null || nextInQueue == slotIndex) {
          solverWaitQueue.remove(slotIndex)
          activeSolverSlot.set(slotIndex)
          solverLeaseUntilMs.set(now + clampedLease)
          return true
        }
      }
      if (!solverWaitQueue.contains(slotIndex)) {
        solverWaitQueue.add(slotIndex)
      }
      return false
    }
  }

  fun releaseSolverLease(slotIndex: Int) {
    if (slotIndex !in 0..3) return
    synchronized(solverLeaseMutex) {
      solverWaitQueue.remove(slotIndex)
      if (activeSolverSlot.get() == slotIndex) {
        activeSolverSlot.set(-1)
        solverLeaseUntilMs.set(0L)
      }
    }
  }

  fun setActiveSlot(slotIndex: Int) {
    if (slotIndex in 0..3) {
      activeSlotIndex = slotIndex
    }
  }

  fun registerPageWebView(slotIndex: Int, webView: WebView?) {
    if (slotIndex in pageWebViewRefs.indices) {
      pageWebViewRefs[slotIndex] = if (webView != null) WeakReference(webView) else null
      if (webView == null) pageUrlRefs[slotIndex] = "about:blank"
    }
  }

  fun updatePageUrl(slotIndex: Int, url: String) {
    if (slotIndex in pageUrlRefs.indices && url.isNotBlank()) {
      pageUrlRefs[slotIndex] = url
    }
  }

  fun updateSlotUserAgent(slotIndex: Int, userAgent: String) {
    if (slotIndex in slotUserAgents.indices && userAgent.isNotBlank()) {
      slotUserAgents[slotIndex] = userAgent
    }
  }

  fun notifyTabUpdated(slotIndex: Int, status: String, url: String) {
    if (slotIndex !in 0..3 || url.isBlank()) return
    updatePageUrl(slotIndex, url)
    val tabId = 1000 + slotIndex
    val changeInfoJson =
      JSONObject()
        .apply {
          put("status", status)
          put("url", url)
        }
        .toString()
    val tabObjJson =
      JSONObject()
        .apply {
          put("id", tabId)
          put("windowId", 1)
          put("index", slotIndex)
          put("active", slotIndex == activeSlotIndex)
          put("status", status)
          put("url", url)
        }
        .toString()

    val js =
      "window.__userExtNotifyTabUpdated && window.__userExtNotifyTabUpdated($tabId, ${JSONObject.quote(changeInfoJson)}, ${JSONObject.quote(tabObjJson)});"
    for ((_, wv) in bgWebViews) {
      wv.post { wv.evaluateJavascript(js, null) }
    }
    for ((_, wv) in offscreenWebViews) {
      wv.post { wv.evaluateJavascript(js, null) }
    }
    activePopupRef?.get()?.second?.let { pwv ->
      pwv.post { pwv.evaluateJavascript(js, null) }
    }
  }

  fun notifyWebRequest(
    phase: String,
    url: String,
    resourceType: String,
    method: String,
    slotIndex: Int,
    statusCode: Int = 200,
  ) {
    if (webRequestEnabledExts.isEmpty() || !url.startsWith("http")) return
    val detailsJson =
      JSONObject()
        .apply {
          put("url", url)
          put("method", method)
          put("type", resourceType)
          put("tabId", if (slotIndex in 0..3) 1000 + slotIndex else -1)
          put("frameId", if (resourceType == "main_frame") 0 else 1)
          put("timeStamp", System.currentTimeMillis().toDouble())
          if (phase == "onCompleted" || phase == "onHeadersReceived") {
            put("statusCode", statusCode)
          }
        }
        .toString()
    val js =
      "window.__userExtNotifyWebRequest && window.__userExtNotifyWebRequest(${JSONObject.quote(phase)}, ${JSONObject.quote(detailsJson)});"
    for (extId in webRequestEnabledExts.keys) {
      bgWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(js, null) } }
      offscreenWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(js, null) } }
    }
  }

  fun trimMemory() {
    val now = System.currentTimeMillis()
    val dIt = pendingDispatches.entries.iterator()
    while (dIt.hasNext()) {
      val entry = dIt.next()
      if (now - entry.value.createdAtMs > 55_000L) {
        dIt.remove()
      }
    }
    if (resolvedPageReplies.size > 120) {
      resolvedPageReplies.clear()
    }
    if (resolvedTabReplies.size > 120) {
      resolvedTabReplies.clear()
    }
    bgContainer.post {
      for (wv in bgWebViews.values) {
        runCatching { wv.clearCache(false) }
      }
      for (wv in offscreenWebViews.values) {
        runCatching { wv.clearCache(false) }
      }
    }
  }

  fun createPageBridge(): UserExtGlobalPageBridge = UserExtGlobalPageBridge()

  @SuppressLint("SetJavaScriptEnabled")
  fun syncBackgroundRunners() {
    val active =
      extensionRepo.extensions.value.filter {
        it.enabled && (it.backgroundScripts.isNotEmpty() || !it.backgroundPage.isNullOrBlank())
      }
    val activeIds = active.map { it.id }.toSet()

    for (existingId in bgWebViews.keys.toList()) {
      if (existingId !in activeIds) {
        bgReadyFlags.remove(existingId)
        pendingBgMessages.remove(existingId)
        pendingOffscreenMessages.remove(existingId)
        webRequestEnabledExts.remove(existingId)
        bgWebViews.remove(existingId)?.let { wv ->
          bgContainer.removeView(wv)
          runCatching {
            wv.stopLoading()
            wv.destroy()
          }
        }
        closeOffscreenWebView(existingId)
      }
    }

    for (ext in active) {
      if (bgWebViews.containsKey(ext.id)) continue
      runCatching {
        bgReadyFlags[ext.id] = false
        val wv = createWorkerContextWebView(ext, markBgReadyOnFinish = true, isOffscreen = false)
        bgWebViews[ext.id] = wv
        bgContainer.addView(wv, FrameLayout.LayoutParams(1, 1))

        val shimTag = "<script>${safeInlineScript(buildExtensionShimJs(ext, ctxType = "bg", slotIndex = -1))}</script>"
        val bgPage = ext.backgroundPage
        val (baseUrl, html) =
          if (!bgPage.isNullOrBlank()) {
            val rawPage =
              extensionRepo.readExtensionFile(ext, bgPage).orEmpty()
                .replace(
                  Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy[\"']?[^>]*>", RegexOption.IGNORE_CASE),
                  "",
                )
            val headRegex = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE)
            val headMatch = headRegex.find(rawPage)
            val patched =
              if (headMatch != null) {
                rawPage.replaceRange(headMatch.range, "${headMatch.value}$shimTag")
              } else {
                "$shimTag$rawPage"
              }
            "https://ext-${ext.id}.local/${bgPage.trimStart('/')}" to patched
          } else {
            val scriptsHtml =
              ext.backgroundScripts.joinToString("\n") { rel ->
                val cleanRel = rel.trimStart('/').removePrefix("./")
                val js = extensionRepo.readExtensionFile(ext, cleanRel).orEmpty()
                val looksLikeModule = ext.backgroundModule || isScriptEsModule(js, cleanRel)
                if (looksLikeModule) {
                  "<script type=\"module\" src=\"https://ext-${ext.id}.local/$cleanRel\"></script>"
                } else {
                  "<script src=\"https://ext-${ext.id}.local/$cleanRel\"></script>"
                }
              }
            val generated =
              """
              <!DOCTYPE html><html><head><meta charset="utf-8">
              $shimTag
              </head><body>
              $scriptsHtml
              </body></html>
              """.trimIndent()
            "https://ext-${ext.id}.local/background.html" to generated
          }

        wv.loadDataWithBaseURL(baseUrl, html, "text/html", "UTF-8", null)
        onExtensionLog?.invoke(0, "[Ext:${ext.name}] Background runtime started")
      }
    }
  }

  @SuppressLint("SetJavaScriptEnabled")
  private fun createWorkerContextWebView(
    ext: InstalledExtension,
    markBgReadyOnFinish: Boolean = false,
    isOffscreen: Boolean = false,
  ): WebView {
    return WebView(context).apply {
      // Keep 1x1 background & offscreen WebViews hardware-capable (with offscreenPreRaster=false) so MV2/MV3 WebGL/ONNX captcha solvers work reliably.
      setBackgroundColor(0x00000000)
      if (WebViewFeature.isFeatureSupported(WebViewFeature.MULTI_PROFILE)) {
        runCatching {
          val workerProfile = ProfileStore.getInstance().getOrCreateProfile("meta_workers")
          WebViewCompat.setProfile(this, workerProfile.name)
        }
      }
      settings.apply {
        javaScriptEnabled = true
        domStorageEnabled = true
        cacheMode = WebSettings.LOAD_NO_CACHE
        mixedContentMode = WebSettings.MIXED_CONTENT_COMPATIBILITY_MODE
        javaScriptCanOpenWindowsAutomatically = true
        mediaPlaybackRequiresUserGesture = false
        setGeolocationEnabled(false)
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M) {
          offscreenPreRaster = false
        }
      }
      addJavascriptInterface(UserExtBridge(ext.id, if (isOffscreen) "offscreen" else "bg"), "__UserExtBridge")
      webChromeClient =
        object : WebChromeClient() {
          override fun onConsoleMessage(consoleMessage: ConsoleMessage): Boolean {
            if (consoleMessage.messageLevel() == ConsoleMessage.MessageLevel.ERROR) {
              onExtensionLog?.invoke(
                0,
                "[Ext:${ext.name}] ${consoleMessage.message()} (line ${consoleMessage.lineNumber()})",
              )
            }
            return super.onConsoleMessage(consoleMessage)
          }
        }
      webViewClient =
        object : WebViewClient() {
          override fun shouldInterceptRequest(
            view: WebView,
            request: WebResourceRequest,
          ): WebResourceResponse? {
            return maybeInterceptExtensionResource(request)
          }

          override fun onPageFinished(view: WebView, url: String?) {
            super.onPageFinished(view, url)
            if (markBgReadyOnFinish) {
              view.postDelayed(
                {
                  if (bgWebViews[ext.id] === view && bgReadyFlags[ext.id] != true) {
                    bgReadyFlags[ext.id] = true
                    flushPendingBgMessages(ext.id)
                    onExtensionLog?.invoke(0, "[Ext:${ext.name}] Background ready")
                  }
                },
                80L,
              )
            } else if (isOffscreen) {
              view.postDelayed(
                {
                  if (offscreenWebViews[ext.id] === view && offscreenReadyFlags[ext.id] != true) {
                    offscreenReadyFlags[ext.id] = true
                    flushPendingOffscreenMessages(ext.id)
                    onExtensionLog?.invoke(0, "[Ext:${ext.name}] Offscreen solver ready")
                  }
                },
                60L,
              )
            }
          }

          override fun onRenderProcessGone(
            view: WebView,
            detail: RenderProcessGoneDetail,
          ): Boolean {
            onExtensionLog?.invoke(
              0,
              "[Ext:${ext.name}] Worker renderer restarted (didCrash=${detail.didCrash()})",
            )
            bgContainer.post {
              if (bgWebViews[ext.id] === view) {
                bgWebViews.remove(ext.id)
                bgReadyFlags[ext.id] = false
                bgContainer.removeView(view)
                runCatching { view.destroy() }
                syncBackgroundRunners()
              } else if (offscreenWebViews[ext.id] === view) {
                offscreenWebViews.remove(ext.id)
                offscreenReadyFlags[ext.id] = false
                offscreenUrls.remove(ext.id)
                bgContainer.removeView(view)
                runCatching { view.destroy() }
              }
            }
            return true
          }
        }
    }
  }

  private fun openOffscreenWebView(extId: String, relUrl: String) {
    val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId } ?: return
    val cleanRel = Uri.decode(relUrl.substringAfter("ext-$extId.local/", relUrl)).trimStart('/').removePrefix("./")
    bgContainer.post {
      // Reuse existing offscreen WebView if pointing to the exact same document to prevent ONNX/WASM thrashing across 4 tabs
      if (offscreenWebViews.containsKey(extId) && offscreenUrls[extId] == cleanRel) {
        return@post
      }
      closeOffscreenWebViewImmediate(extId)
      runCatching {
        offscreenReadyFlags[extId] = false
        offscreenUrls[extId] = cleanRel
        val rawHtml =
          extensionRepo.readExtensionFile(ext, cleanRel).orEmpty()
            .replace(
              Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy[\"']?[^>]*>", RegexOption.IGNORE_CASE),
              "",
            )
        val shimTag = "<script>${safeInlineScript(buildExtensionShimJs(ext, ctxType = "offscreen", slotIndex = -1))}</script>"
        val headRegex = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE)
        val headMatch = headRegex.find(rawHtml)
        val patched =
          if (headMatch != null) {
            rawHtml.replaceRange(headMatch.range, "${headMatch.value}$shimTag")
          } else {
            "$shimTag$rawHtml"
          }
        val offWv = createWorkerContextWebView(ext, markBgReadyOnFinish = false, isOffscreen = true)
        offscreenWebViews[extId] = offWv
        bgContainer.addView(offWv, FrameLayout.LayoutParams(1, 1))
        offWv.loadDataWithBaseURL("https://ext-$extId.local/$cleanRel", patched, "text/html", "UTF-8", null)
        onExtensionLog?.invoke(0, "[Ext:${ext.name}] Offscreen document loading ($cleanRel)")
      }
    }
  }

  private fun closeOffscreenWebViewImmediate(extId: String) {
    offscreenReadyFlags.remove(extId)
    offscreenUrls.remove(extId)
    offscreenWebViews.remove(extId)?.let { wv ->
      bgContainer.removeView(wv)
      runCatching {
        wv.stopLoading()
        wv.destroy()
      }
    }
  }

  private fun closeOffscreenWebView(extId: String) {
    offscreenReadyFlags.remove(extId)
    offscreenUrls.remove(extId)
    offscreenWebViews.remove(extId)?.let { wv ->
      bgContainer.post {
        bgContainer.removeView(wv)
        runCatching {
          wv.stopLoading()
          wv.destroy()
        }
      }
    }
  }

  fun maybeInterceptExtensionResource(request: WebResourceRequest): WebResourceResponse? {
    val uri = request.url ?: return null
    val host = uri.host?.lowercase(Locale.US) ?: return null
    if (!host.startsWith("ext-") || !host.endsWith(".local")) return null

    val corsHeaders =
      mapOf(
        "Access-Control-Allow-Origin" to "*",
        "Access-Control-Allow-Methods" to "GET, POST, OPTIONS",
        "Access-Control-Allow-Headers" to "*",
        "Cross-Origin-Resource-Policy" to "cross-origin",
      )
    if (request.method.equals("OPTIONS", ignoreCase = true)) {
      return WebResourceResponse("text/plain", "utf-8", 204, "No Content", corsHeaders, ByteArrayInputStream(ByteArray(0)))
    }

    val extId = host.removePrefix("ext-").removeSuffix(".local")
    val ext = extensionRepo.extensions.value.firstOrNull { it.id.equals(extId, ignoreCase = true) } ?: return null
    val relPath = uri.path?.trimStart('/').orEmpty()
    if (relPath.isBlank()) return null

    val bytes = extensionRepo.readExtensionBytes(ext, relPath) ?: return null
    val mime = guessMimeType(relPath)
    val encoding = if (mime.startsWith("text/") || mime == "application/javascript" || mime == "application/json") "UTF-8" else null
    val lowerRel = relPath.lowercase(Locale.US)
    val isCacheableAsset =
      lowerRel.endsWith(".wasm") ||
        lowerRel.endsWith(".ort") ||
        lowerRel.endsWith(".onnx") ||
        lowerRel.endsWith(".bin") ||
        lowerRel.endsWith(".tflite") ||
        lowerRel.endsWith(".js") ||
        lowerRel.endsWith(".mjs")
    val headers =
      if (isCacheableAsset) {
        corsHeaders + ("Cache-Control" to "public, max-age=300")
      } else {
        corsHeaders
      }
    return WebResourceResponse(mime, encoding, 200, "OK", headers, ByteArrayInputStream(bytes))
  }

  fun injectIntoActivePages() {
    for (slot in pageWebViewRefs.indices) {
      val wv = pageWebViewRefs[slot]?.get() ?: continue
      val url = pageUrlRefs[slot]
      if (url.startsWith("http://") || url.startsWith("https://")) {
        wv.post {
          injectMatchingScripts(wv, url, "document_start", slot)
          injectMatchingScripts(wv, url, "document_idle", slot)
        }
      }
    }
  }

  fun injectMatchingScripts(webView: WebView, url: String, runAt: String, slotIndex: Int) {
    val matches = extensionRepo.matchingRulesForUrl(url, runAtFilter = runAt)
    if (matches.isEmpty()) return

    val groupedByExt = matches.groupBy { it.first }
    for ((ext, rules) in groupedByExt) {
      val cssList = rules.flatMap { it.second.cssFiles }.distinct()
      val jsList = rules.flatMap { it.second.jsFiles }.distinct()
      if (cssList.isEmpty() && jsList.isEmpty()) continue

      val shimAndCss = StringBuilder()
      shimAndCss.append(buildExtensionShimJs(ext, ctxType = "page", slotIndex = slotIndex)).append("\n")
      if (cssList.isNotEmpty()) {
        shimAndCss.append("(function(){\n")
        for (cssRel in cssList) {
          val css = extensionRepo.readExtensionFile(ext, cssRel) ?: continue
          val safeCssKey = "${ext.id}_${cssRel}".replace(Regex("[^a-zA-Z0-9_]"), "_")
          shimAndCss.append(
            """
            try {
              if (!document.getElementById('__userExtCss_$safeCssKey')) {
                var s = document.createElement('style');
                s.id = '__userExtCss_$safeCssKey';
                s.textContent = ${JSONObject.quote(css)};
                (document.head || document.documentElement).appendChild(s);
              }
            } catch(e){}
            """.trimIndent()
          ).append("\n")
        }
        shimAndCss.append("})();")
      }
      webView.evaluateJavascript(shimAndCss.toString(), null)

      for (jsRel in jsList) {
        val cleanJs = jsRel.trimStart('/').removePrefix("./")
        val rawJs = extensionRepo.readExtensionFile(ext, cleanJs) ?: continue
        val sanitizedJs = rawJs.replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
        val safeJsKey = "${ext.id}_${cleanJs}".replace(Regex("[^a-zA-Z0-9_]"), "_")
        if (isScriptEsModule(rawJs, cleanJs)) {
          val moduleInject =
            """
            (function(){
              var runKey = '__userExtRan_$safeJsKey';
              if (window[runKey]) return;
              window[runKey] = true;
              var s = document.createElement('script');
              s.type = 'module';
              s.src = ${JSONObject.quote("https://ext-${ext.id}.local/$cleanJs")};
              (document.head || document.documentElement).appendChild(s);
            })();
            """.trimIndent()
          webView.evaluateJavascript(moduleInject, null)
        } else {
          val directScript =
            """
            (function(){
              var runKey = '__userExtRan_$safeJsKey';
              if (window[runKey]) return;
              window[runKey] = true;
              try {
            $sanitizedJs
              } catch(e) {
                try {
                  if (window.__UserExtGlobalBridge && window.__UserExtGlobalBridge.logMsg) {
                    window.__UserExtGlobalBridge.logMsg($slotIndex, ${JSONObject.quote(ext.name)}, 'Content script error ($jsRel): ' + (e && e.message || e));
                  }
                } catch(_){}
              }
            })();
            """.trimIndent()
          webView.evaluateJavascript(directScript, null)
        }
      }
    }
  }

  fun maybeInterceptSubframeForExtensions(
    request: WebResourceRequest,
    cookieManager: CookieManager,
    slotIndex: Int,
  ): WebResourceResponse? {
    if (request.isForMainFrame) return null
    if (!request.method.equals("GET", ignoreCase = true)) return null
    if (extensionRepo.extensions.value.none { it.enabled }) return null
    val url = request.url?.toString().orEmpty()
    val accept = request.requestHeaders["Accept"] ?: request.requestHeaders["accept"] ?: ""
    val lower = url.lowercase(Locale.US)
    val pathOnly = (request.url?.path ?: "").lowercase(Locale.US)

    val isNonDocSubresource =
      pathOnly.endsWith(".js") ||
        pathOnly.endsWith(".mjs") ||
        pathOnly.endsWith(".css") ||
        pathOnly.endsWith(".png") ||
        pathOnly.endsWith(".jpg") ||
        pathOnly.endsWith(".jpeg") ||
        pathOnly.endsWith(".gif") ||
        pathOnly.endsWith(".webp") ||
        pathOnly.endsWith(".svg") ||
        pathOnly.endsWith(".woff") ||
        pathOnly.endsWith(".woff2") ||
        pathOnly.endsWith(".wasm") ||
        pathOnly.endsWith(".ort") ||
        pathOnly.endsWith(".mp3") ||
        pathOnly.endsWith(".wav") ||
        pathOnly.endsWith(".ogg") ||
        pathOnly.contains("/recaptcha/api2/payload") ||
        pathOnly.contains("/recaptcha/enterprise/payload") ||
        pathOnly.contains("/recaptcha/api2/reload") ||
        pathOnly.contains("/recaptcha/enterprise/reload") ||
        pathOnly.contains("/recaptcha/api2/userverify") ||
        pathOnly.contains("/recaptcha/enterprise/userverify") ||
        pathOnly.contains("/recaptcha/api2/clr") ||
        pathOnly.contains("/recaptcha/enterprise/clr") ||
        pathOnly.contains("/recaptcha/api2/replaceimage") ||
        pathOnly.contains("/recaptcha/enterprise/replaceimage") ||
        pathOnly.contains("/recaptcha/api2/log") ||
        pathOnly.contains("/recaptcha/enterprise/log") ||
        pathOnly.contains("/recaptcha/api2/webworker") ||
        pathOnly.contains("/recaptcha/enterprise/webworker")
    if (isNonDocSubresource) return null

    val isDocPath =
      pathOnly.contains("/recaptcha/") ||
        lower.contains("fbsbx.com/captcha") ||
        lower.contains("facebook.com/captcha") ||
        lower.contains("meta.com/captcha") ||
        lower.contains("hcaptcha.com") ||
        lower.contains("challenges.cloudflare.com") ||
        lower.contains("arkoselabs.com") ||
        lower.contains("funcaptcha.com") ||
        pathOnly.contains("captcha")
    val looksHtml =
      accept.contains("text/html", ignoreCase = true) ||
        isDocPath
    if (!looksHtml) return null

    val fetchUrl = extensionRepo.rewriteUrlForDnr(url, "sub_frame")
    val allFrameRules =
      (extensionRepo.matchingRulesForUrl(fetchUrl, runAtFilter = null, requireAllFrames = true) +
        extensionRepo.matchingRulesForUrl(url, runAtFilter = null, requireAllFrames = true))
        .distinctBy { it.first.id to it.second }
    if (allFrameRules.isEmpty()) return null

    // Avoid intercepting arbitrary non-captcha <all_urls> iframes (such as Meta internal auth/telemetry iframes) with OkHttp.
    val hasExplicitRule =
      allFrameRules.any { (_, rule) ->
        rule.matches.any { m -> m != "<all_urls>" && m != "*" && !m.startsWith("*://*/*") }
      }
    val hasDnrRewrite = fetchUrl != url
    if (!isDocPath && !hasExplicitRule && !hasDnrRewrite) return null

    return runCatching {
      val headerMap = LinkedHashMap<String, String>()
      var hasUa = false
      var hasLang = false
      var hasAccept = false
      for ((k, v) in request.requestHeaders) {
        if (
          !k.equals("Accept-Encoding", ignoreCase = true) &&
            !k.equals("Host", ignoreCase = true) &&
            !k.equals("Content-Length", ignoreCase = true) &&
            !k.equals("Connection", ignoreCase = true)
        ) {
          if (k.equals("User-Agent", ignoreCase = true)) hasUa = true
          if (k.equals("Accept-Language", ignoreCase = true)) hasLang = true
          if (k.equals("Accept", ignoreCase = true)) hasAccept = true
          headerMap[k] = v
        }
      }
      if (!hasUa) {
        val fallbackUa =
          slotUserAgents.getOrNull(slotIndex)?.takeIf { it.isNotBlank() }
            ?: "Mozilla/5.0 (Linux; Android 14) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36"
        headerMap["User-Agent"] = fallbackUa
      }
      if (!hasLang) {
        headerMap["Accept-Language"] = "en-US,en;q=0.9"
      }
      if (!hasAccept) {
        headerMap["Accept"] = "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8"
      }
      extensionRepo.applyDnrHeaderModifications(fetchUrl, "sub_frame", headerMap)

      val reqBuilder = Request.Builder().url(fetchUrl)
      for ((k, v) in headerMap) {
        runCatching { reqBuilder.header(k, v) }
      }

      val cookieHeader =
        cookieManager.getCookie(fetchUrl)?.takeIf { it.isNotBlank() }
          ?: cookieManager.getCookie(url)
      if (!cookieHeader.isNullOrBlank()) {
        runCatching { reqBuilder.header("Cookie", cookieHeader) }
      }
      val frameCookieJar =
        object : CookieJar {
          override fun loadForRequest(url: HttpUrl): List<Cookie> {
            val raw = cookieManager.getCookie(url.toString()).orEmpty()
            if (raw.isBlank()) return emptyList()
            return raw.split(";").mapNotNull { part ->
              val trimmed = part.trim()
              val eq = trimmed.indexOf('=')
              if (eq <= 0) return@mapNotNull null
              val name = trimmed.substring(0, eq).trim()
              val value = trimmed.substring(eq + 1).trim()
              if (name.isEmpty()) return@mapNotNull null
              runCatching {
                Cookie.Builder()
                  .name(name)
                  .value(value)
                  .hostOnlyDomain(url.host)
                  .path("/")
                  .apply { if (url.isHttps) secure() }
                  .build()
              }.getOrNull()
            }
          }

          override fun saveFromResponse(url: HttpUrl, cookies: List<Cookie>) {
            val u = url.toString()
            for (c in cookies) {
              runCatching { cookieManager.setCookie(u, c.toString()) }
            }
          }
        }
      NativeHttpClient.client
        .newBuilder()
        .cookieJar(frameCookieJar)
        .build()
        .newCall(reqBuilder.build())
        .execute()
        .use { resp ->
          val finalUrl = resp.request.url.toString()
          for (sc in resp.headers("Set-Cookie")) {
            if (sc.isNotBlank()) {
              cookieManager.setCookie(url, sc)
              if (fetchUrl != url) cookieManager.setCookie(fetchUrl, sc)
              if (finalUrl != fetchUrl && finalUrl != url) cookieManager.setCookie(finalUrl, sc)
            }
          }
          val contentType = resp.header("Content-Type").orEmpty()
          if (!resp.isSuccessful || !contentType.contains("text/html", ignoreCase = true)) {
            if (isDocPath) {
              onExtensionLog?.invoke(
                slotIndex,
                "[ExtFrame] Skipped ${Uri.parse(fetchUrl).path ?: fetchUrl}: HTTP ${resp.code} ($contentType)",
              )
            }
            return@use null
          }
          val rawHtml = resp.body?.string() ?: return@use null
          val html =
            rawHtml.replace(
              Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy[\"']?[^>]*>", RegexOption.IGNORE_CASE),
              "",
            )

          val startPayload = StringBuilder()
          val idlePayload = StringBuilder()

          for ((ext, rules) in allFrameRules.groupBy { it.first }) {
            val startRules = rules.filter { it.second.runAt == "document_start" }
            val idleRules = rules.filter { it.second.runAt != "document_start" }

            if (startRules.isNotEmpty()) {
              startPayload.append(
                buildSubframeExternalBlock(
                  ext = ext,
                  cssFiles = startRules.flatMap { it.second.cssFiles }.distinct(),
                  jsFiles = startRules.flatMap { it.second.jsFiles }.distinct(),
                  slotIndex = slotIndex,
                  defer = false,
                )
              )
            }
            if (idleRules.isNotEmpty()) {
              idlePayload.append(
                buildSubframeExternalBlock(
                  ext = ext,
                  cssFiles = idleRules.flatMap { it.second.cssFiles }.distinct(),
                  jsFiles = idleRules.flatMap { it.second.jsFiles }.distinct(),
                  slotIndex = slotIndex,
                  defer = true,
                )
              )
            }
            onExtensionLog?.invoke(slotIndex, "[Ext:${ext.name}] Active in frame: ${Uri.parse(fetchUrl).path ?: fetchUrl}")
          }

          var modified = html
          if (startPayload.isNotEmpty()) {
            val headRegex = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE)
            val headMatch = headRegex.find(modified)
            modified =
              if (headMatch != null) {
                modified.replaceRange(headMatch.range, "${headMatch.value}$startPayload")
              } else {
                "$startPayload$modified"
              }
          }
          if (idlePayload.isNotEmpty()) {
            val bodyRegex = Regex("</body\\s*>", RegexOption.IGNORE_CASE)
            val bodyMatch = bodyRegex.findAll(modified).lastOrNull()
            modified =
              if (bodyMatch != null) {
                modified.replaceRange(bodyMatch.range, "$idlePayload${bodyMatch.value}")
              } else {
                "$modified$idlePayload"
              }
          }

          val respHeaders =
            LinkedHashMap<String, String>().apply {
              put("Cache-Control", "no-store, no-cache, must-revalidate")
              put("Pragma", "no-cache")
            }
          extensionRepo.applyDnrHeaderModifications(fetchUrl, "sub_frame", respHeaders)

          WebResourceResponse(
            "text/html",
            "UTF-8",
            200,
            "OK",
            respHeaders,
            ByteArrayInputStream(modified.toByteArray(Charsets.UTF_8)),
          )
        }
    }.onFailure { t ->
      onExtensionLog?.invoke(slotIndex, "[ExtFrame] Error loading subframe: ${t.message}")
    }.getOrNull()
  }

  private fun safeInlineScript(js: String): String =
    js.replace("</script", "<\\/script", ignoreCase = true)

  private fun isScriptEsModule(rawJs: String, path: String): Boolean {
    if (path.endsWith(".mjs", ignoreCase = true)) return true
    var stripped = rawJs.take(4096).trimStart()
    while (true) {
      val next =
        stripped
          .replace(Regex("^/\\*[\\s\\S]*?\\*/"), "")
          .replace(Regex("^//[^\\r\\n]*"), "")
          .replace(Regex("^[\"']use strict[\"'];?"), "")
          .trimStart()
      if (next == stripped) break
      stripped = next
    }
    // Bundled IIFEs/UMD start with "(", "!", ";", "var ", etc., never top-level ES import/export statements.
    return Regex("^(?:import\\s+(?:\\*|\\{|['\"]|[A-Za-z_\$][\\w\$]*\\s+from\\s)|export\\s+(?:default\\b|const\\b|let\\b|var\\b|function\\b|async\\s+function\\b|class\\b|\\{|\\*))")
      .containsMatchIn(stripped)
  }

  private fun buildSubframeExternalBlock(
    ext: InstalledExtension,
    cssFiles: List<String>,
    jsFiles: List<String>,
    slotIndex: Int,
    defer: Boolean,
  ): String = buildString {
    append("<script>")
    append(safeInlineScript(buildExtensionShimJs(ext, ctxType = "page", slotIndex = slotIndex)))
    append("</script>")
    for (cssRel in cssFiles) {
      val cleanCss = cssRel.trimStart('/').removePrefix("./")
      if (cleanCss.isNotBlank()) {
        append("<link rel=\"stylesheet\" href=\"https://ext-${ext.id}.local/$cleanCss\">")
      }
    }
    val deferAttr = if (defer) " defer" else ""
    for (jsRel in jsFiles) {
      val cleanJs = jsRel.trimStart('/').removePrefix("./")
      if (cleanJs.isNotBlank()) {
        val head = extensionRepo.readExtensionFileHead(ext, cleanJs, 4096).orEmpty()
        val isMod = isScriptEsModule(head, cleanJs)
        val typeAttr = if (isMod) " type=\"module\"" else ""
        append("<script$typeAttr$deferAttr src=\"https://ext-${ext.id}.local/$cleanJs\"></script>")
      }
    }
  }

  @SuppressLint("SetJavaScriptEnabled")
  fun createPopupWebView(ext: InstalledExtension): WebView {
    return WebView(context).apply {
      setBackgroundColor(0xFF111827.toInt())
      if (WebViewFeature.isFeatureSupported(WebViewFeature.MULTI_PROFILE)) {
        runCatching {
          val workerProfile = ProfileStore.getInstance().getOrCreateProfile("meta_workers")
          WebViewCompat.setProfile(this, workerProfile.name)
        }
      }
      settings.javaScriptEnabled = true
      settings.domStorageEnabled = true
      settings.cacheMode = WebSettings.LOAD_NO_CACHE
      settings.setSupportZoom(false)
      settings.builtInZoomControls = false
      settings.displayZoomControls = false
      addJavascriptInterface(UserExtBridge(ext.id, "popup"), "__UserExtBridge")
      webChromeClient =
        object : WebChromeClient() {
          override fun onConsoleMessage(consoleMessage: ConsoleMessage): Boolean {
            if (consoleMessage.messageLevel() == ConsoleMessage.MessageLevel.ERROR) {
              onExtensionLog?.invoke(0, "[Popup:${ext.name}] ${consoleMessage.message()}")
            }
            return super.onConsoleMessage(consoleMessage)
          }
        }
      webViewClient =
        object : WebViewClient() {
          override fun shouldInterceptRequest(
            view: WebView,
            request: WebResourceRequest,
          ): WebResourceResponse? {
            return maybeInterceptExtensionResource(request)
          }

          override fun onPageStarted(view: WebView, url: String?, favicon: android.graphics.Bitmap?) {
            view.evaluateJavascript(buildExtensionShimJs(ext, ctxType = "popup", slotIndex = -1), null)
          }
        }
      activePopupRef = WeakReference(ext.id to this)

      val popupRel = ext.popupPath ?: ext.optionsPath ?: "popup.html"
      val rawHtml =
        extensionRepo.readExtensionFile(ext, popupRel).orEmpty()
          .replace(
            Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy[\"']?[^>]*>", RegexOption.IGNORE_CASE),
            "",
          )
      val shimTag = "<script>${safeInlineScript(buildExtensionShimJs(ext, ctxType = "popup", slotIndex = -1))}</script>"
      val headRegex = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE)
      val headMatch = headRegex.find(rawHtml)
      val patchedHtml =
        if (headMatch != null) {
          rawHtml.replaceRange(headMatch.range, "${headMatch.value}$shimTag")
        } else {
          "$shimTag$rawHtml"
        }
      val cleanRel = popupRel.trimStart('/').removePrefix("./")
      val baseUrl = "https://ext-${ext.id}.local/$cleanRel"
      loadDataWithBaseURL(baseUrl, patchedHtml, "text/html", "UTF-8", null)
    }
  }

  fun destroyAll() {
    for (wv in bgWebViews.values) {
      runCatching {
        bgContainer.removeView(wv)
        wv.stopLoading()
        wv.destroy()
      }
    }
    bgWebViews.clear()
    bgReadyFlags.clear()
    pendingBgMessages.clear()
    pendingOffscreenMessages.clear()
    for (wv in offscreenWebViews.values) {
      runCatching {
        bgContainer.removeView(wv)
        wv.stopLoading()
        wv.destroy()
      }
    }
    offscreenWebViews.clear()
    offscreenReadyFlags.clear()
    offscreenUrls.clear()
    activePorts.clear()
  }

  private fun encodeJsonValue(v: Any?): String {
    return when (v) {
      null, JSONObject.NULL -> "null"
      is String -> JSONObject.quote(v)
      is Boolean -> v.toString()
      is Number -> v.toString()
      is JSONObject -> v.toString()
      is JSONArray -> v.toString()
      else -> JSONObject.quote(v.toString())
    }
  }

  private fun getExtStore(extId: String): ConcurrentHashMap<String, String> {
    return extStores.getOrPut(extId) {
      val map = ConcurrentHashMap<String, String>()
      val file = File(extStorageDir, "$extId.json")
      if (file.exists()) {
        runCatching {
          val obj = JSONObject(file.readText(Charsets.UTF_8))
          val it = obj.keys()
          while (it.hasNext()) {
            val k = it.next()
            map[k] = encodeJsonValue(obj.opt(k))
          }
        }
      }
      map
    }
  }

  private fun persistExtStore(extId: String, map: ConcurrentHashMap<String, String>) {
    scope.launch {
      runCatching {
        val obj = JSONObject()
        for ((k, raw) in map) {
          obj.put(k, parseVal(raw))
        }
        File(extStorageDir, "$extId.json").writeText(obj.toString(), Charsets.UTF_8)
      }
    }
  }

  private fun performStorageGet(extId: String, keysJson: String): String {
    val map = getExtStore(extId)
    val out = JSONObject()
    val trimmed = keysJson.trim()
    if (trimmed == "null" || trimmed.isEmpty()) {
      for ((k, v) in map) runCatching { out.put(k, parseVal(v)) }
      return out.toString()
    }
    val keys = mutableListOf<String>()
    if (trimmed.startsWith("[")) {
      val arr = JSONArray(trimmed)
      for (i in 0 until arr.length()) keys.add(arr.optString(i))
    } else if (trimmed.startsWith("{")) {
      val obj = JSONObject(trimmed)
      val it = obj.keys()
      while (it.hasNext()) {
        val k = it.next()
        keys.add(k)
        out.put(k, obj.get(k))
      }
    } else {
      keys.add(trimmed.trim('"'))
    }
    for (k in keys) {
      map[k]?.let { runCatching { out.put(k, parseVal(it)) } }
    }
    return out.toString()
  }

  private fun performStorageSet(extId: String, objJson: String) {
    val map = getExtStore(extId)
    val obj = runCatching { JSONObject(objJson) }.getOrNull() ?: return
    val changes = JSONObject()
    val it = obj.keys()
    while (it.hasNext()) {
      val k = it.next()
      val v = obj.opt(k)
      val oldRaw = map[k]
      val newSerialized = encodeJsonValue(v)
      map[k] = newSerialized
      val changeEntry =
        JSONObject().apply {
          if (oldRaw != null) put("oldValue", parseVal(oldRaw))
          put("newValue", v ?: JSONObject.NULL)
        }
      changes.put(k, changeEntry)
    }
    persistExtStore(extId, map)
    broadcastStorageChanged(extId, changes.toString())
  }

  private fun performStorageRemove(extId: String, keysJson: String) {
    val map = getExtStore(extId)
    val arr = runCatching { JSONArray(keysJson) }.getOrNull() ?: return
    val changes = JSONObject()
    for (i in 0 until arr.length()) {
      val k = arr.optString(i)
      val oldRaw = map.remove(k)
      if (oldRaw != null) {
        changes.put(k, JSONObject().apply { put("oldValue", parseVal(oldRaw)) })
      }
    }
    persistExtStore(extId, map)
    broadcastStorageChanged(extId, changes.toString())
  }

  private fun performStorageClear(extId: String) {
    val map = getExtStore(extId)
    val changes = JSONObject()
    for ((k, oldRaw) in map) {
      changes.put(k, JSONObject().apply { put("oldValue", parseVal(oldRaw)) })
    }
    map.clear()
    persistExtStore(extId, map)
    if (changes.length() > 0) {
      broadcastStorageChanged(extId, changes.toString())
    }
  }

  private fun performSessionGet(extId: String, keysJson: String): String {
    val map = sessionStores.getOrPut(extId) { ConcurrentHashMap() }
    val out = JSONObject()
    val trimmed = keysJson.trim()
    if (trimmed == "null" || trimmed.isEmpty()) {
      for ((k, v) in map) runCatching { out.put(k, parseVal(v)) }
      return out.toString()
    }
    val keys = mutableListOf<String>()
    if (trimmed.startsWith("[")) {
      val arr = JSONArray(trimmed)
      for (i in 0 until arr.length()) keys.add(arr.optString(i))
    } else if (trimmed.startsWith("{")) {
      val obj = JSONObject(trimmed)
      val it = obj.keys()
      while (it.hasNext()) {
        val k = it.next()
        keys.add(k)
        out.put(k, obj.get(k))
      }
    } else {
      keys.add(trimmed.trim('"'))
    }
    for (k in keys) {
      map[k]?.let { runCatching { out.put(k, parseVal(it)) } }
    }
    return out.toString()
  }

  private fun performSessionSet(extId: String, objJson: String) {
    val map = sessionStores.getOrPut(extId) { ConcurrentHashMap() }
    val obj = runCatching { JSONObject(objJson) }.getOrNull() ?: return
    val changes = JSONObject()
    val it = obj.keys()
    while (it.hasNext()) {
      val k = it.next()
      val v = obj.opt(k)
      val oldRaw = map[k]
      map[k] = encodeJsonValue(v)
      changes.put(
        k,
        JSONObject().apply {
          if (oldRaw != null) put("oldValue", parseVal(oldRaw))
          put("newValue", v ?: JSONObject.NULL)
        },
      )
    }
    broadcastStorageChanged(extId, changes.toString())
  }

  private fun performSessionRemove(extId: String, keysJson: String) {
    val map = sessionStores[extId] ?: return
    val arr = runCatching { JSONArray(keysJson) }.getOrNull() ?: return
    val changes = JSONObject()
    for (i in 0 until arr.length()) {
      val k = arr.optString(i)
      val oldRaw = map.remove(k)
      if (oldRaw != null) {
        changes.put(k, JSONObject().apply { put("oldValue", parseVal(oldRaw)) })
      }
    }
    if (changes.length() > 0) broadcastStorageChanged(extId, changes.toString())
  }

  private fun performSessionClear(extId: String) {
    val map = sessionStores[extId] ?: return
    map.clear()
  }

  private fun broadcastToFramesJs(
    action: String,
    extId: String,
    p1: String,
    p2: String = "",
    p3: String = "",
    p4: Int = 0,
  ): String {
    return """
      (function(act, eid, a, b, c, fId){
        if (act === 'storage' && window.__userExtNotifyStorageChanged) window.__userExtNotifyStorageChanged(eid, a);
        if (act === 'resolve' && window.__userExtResolvePageMsg) window.__userExtResolvePageMsg(eid, a, b);
        if (act === 'contentMsg' && window.__userExtDispatchToContent) window.__userExtDispatchToContent(eid, a, b, fId);
        if (act === 'scriptingEval' && window.__userExtRunScripting) window.__userExtRunScripting(eid, a, b, c, fId);
        if (act === 'portConnect' && window.__userExtOnPortConnect && (!fId || fId <= 0 || window.__metaExtFrameId === fId)) window.__userExtOnPortConnect(a, b, c);
        if (act === 'portMsg' && window.__userExtOnPortMsg) window.__userExtOnPortMsg(eid, a, b);
        if (act === 'portDisc' && window.__userExtOnPortDisconnect) window.__userExtOnPortDisconnect(eid, a);
        function relay(win){
          try {
            for (var i = 0; i < win.frames.length; i++) {
              try {
                win.frames[i].postMessage({ __metaExtForward: act, extId: eid, a: a, b: b, c: c, frameId: fId }, '*');
                relay(win.frames[i]);
              } catch(e){}
            }
          } catch(e){}
        }
        relay(window);
      })(${JSONObject.quote(action)}, ${JSONObject.quote(extId)}, ${JSONObject.quote(p1)}, ${JSONObject.quote(p2)}, ${JSONObject.quote(p3)}, $p4);
    """.trimIndent()
  }

  private fun broadcastStorageChanged(extId: String, changesJson: String) {
    val bgJs =
      "window.__userExtNotifyStorageChanged && window.__userExtNotifyStorageChanged(${JSONObject.quote(extId)}, ${JSONObject.quote(changesJson)});"
    bgWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(bgJs, null) } }
    offscreenWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(bgJs, null) } }
    activePopupRef?.get()?.let { (pExtId, pwv) ->
      if (pExtId == extId) {
        pwv.post { pwv.evaluateJavascript(bgJs, null) }
      }
    }
    val pageJs = broadcastToFramesJs("storage", extId, changesJson)
    for (ref in pageWebViewRefs) {
      val wv = ref?.get() ?: continue
      wv.post { wv.evaluateJavascript(pageJs, null) }
    }
  }

  private fun flushPendingBgMessages(extId: String) {
    val queue = pendingBgMessages[extId] ?: return
    while (true) {
      val item = queue.poll() ?: break
      dispatchMessageToBackground(
        extId = extId,
        slotIndex = item.slotIndex,
        reqId = item.reqId,
        msgJson = item.msgJson,
        senderUrl = item.senderUrl,
        frameId = item.frameId,
        senderCtx = item.senderCtx,
      )
    }
  }

  private fun flushPendingOffscreenMessages(extId: String) {
    val offWv = offscreenWebViews[extId] ?: return
    val queue = pendingOffscreenMessages[extId] ?: return
    while (true) {
      val item = queue.poll() ?: break
      val tabUrl = if (item.slotIndex in pageUrlRefs.indices) pageUrlRefs[item.slotIndex] else ""
      pendingDispatches[item.reqId] = PendingDispatch(extId, item.slotIndex, AtomicInteger(1))
      val callJs =
        "window.__userExtDispatch && window.__userExtDispatch(${JSONObject.quote(item.reqId)}, ${item.slotIndex}, ${JSONObject.quote(item.msgJson)}, false, ${JSONObject.quote(item.senderUrl)}, ${item.frameId}, ${JSONObject.quote(tabUrl)});"
      offWv.post { offWv.evaluateJavascript(callJs, null) }
    }
  }

  private fun dispatchMessageToBackground(
    extId: String,
    slotIndex: Int,
    reqId: String,
    msgJson: String,
    senderUrl: String = "",
    frameId: Int = 0,
    senderCtx: String = "page",
  ) {
    val bgWv = bgWebViews[extId]
    val offWv = offscreenWebViews[extId]
    val popupWv = activePopupRef?.get()?.takeIf { it.first == extId }?.second
    val isBgReady = bgWv != null && bgReadyFlags[extId] == true
    val isOffReady = offWv != null && offscreenReadyFlags[extId] == true
    val hasBgSpec =
      extensionRepo.extensions.value.any {
        it.id == extId && it.enabled && (it.backgroundScripts.isNotEmpty() || !it.backgroundPage.isNullOrBlank())
      }

    // Wait if sender wants background and background hasn't finished booting yet
    if (senderCtx != "bg" && !isBgReady && !isOffReady && (bgWv != null || hasBgSpec)) {
      pendingBgMessages.getOrPut(extId) { ConcurrentLinkedQueue() }
        .add(PendingBgMessage(slotIndex, reqId, msgJson, senderUrl, frameId, senderCtx))
      if (bgWv == null) {
        bgContainer.post { syncBackgroundRunners() }
      }
      return
    }

    // Wait if offscreen document is currently loading and no ready receiver exists (e.g. bg -> offscreen)
    val offLoading = offWv != null && !isOffReady && senderCtx != "offscreen"
    val targets = mutableListOf<WebView>()
    if (senderCtx != "bg" && bgWv != null && isBgReady) targets.add(bgWv)
    if (senderCtx != "offscreen" && offWv != null && isOffReady) targets.add(offWv)
    if (senderCtx != "popup" && senderCtx != "page" && popupWv != null) targets.add(popupWv)

    if (targets.isEmpty() && offLoading) {
      pendingOffscreenMessages.getOrPut(extId) { ConcurrentLinkedQueue() }
        .add(PendingBgMessage(slotIndex, reqId, msgJson, senderUrl, frameId, senderCtx))
      return
    }

    if (targets.isEmpty()) {
      resolvePageMessage(extId, slotIndex, reqId, "null")
      return
    }

    val msgRecord = PendingBgMessage(slotIndex, reqId, msgJson, senderUrl, frameId, senderCtx)
    pendingDispatches[reqId] =
      PendingDispatch(
        extId = extId,
        slotIndex = slotIndex,
        remaining = AtomicInteger(targets.size),
        deferToOffscreen = offLoading,
        deferredMsg = if (offLoading) msgRecord else null,
      )
    val tabUrl = if (slotIndex in pageUrlRefs.indices) pageUrlRefs[slotIndex] else ""
    val callJs =
      "window.__userExtDispatch && window.__userExtDispatch(${JSONObject.quote(reqId)}, $slotIndex, ${JSONObject.quote(msgJson)}, false, ${JSONObject.quote(senderUrl)}, $frameId, ${JSONObject.quote(tabUrl)});"
    for (target in targets) {
      target.post { target.evaluateJavascript(callJs, null) }
    }
  }

  private fun onWorkerReply(extId: String, slotIndex: Int, reqId: String, replyJson: String) {
    val dispatch = pendingDispatches[reqId]
    if (dispatch == null) {
      if (replyJson != "__NO_HANDLER__") {
        resolvePageMessage(extId, slotIndex, reqId, replyJson)
      }
      return
    }
    if (replyJson == "__NO_HANDLER__") {
      if (dispatch.remaining.decrementAndGet() <= 0 && dispatch.resolved.compareAndSet(false, true)) {
        pendingDispatches.remove(reqId)
        val deferred = dispatch.deferredMsg
        if (dispatch.deferToOffscreen && deferred != null && offscreenWebViews.containsKey(extId)) {
          if (offscreenReadyFlags[extId] == true) {
            pendingOffscreenMessages.getOrPut(extId) { ConcurrentLinkedQueue() }.add(deferred)
            flushPendingOffscreenMessages(extId)
          } else {
            pendingOffscreenMessages.getOrPut(extId) { ConcurrentLinkedQueue() }.add(deferred)
          }
        } else {
          resolvePageMessage(extId, slotIndex, reqId, "null")
        }
      }
    } else if (dispatch.resolved.compareAndSet(false, true)) {
      pendingDispatches.remove(reqId)
      resolvePageMessage(extId, slotIndex, reqId, replyJson)
    }
  }

  private fun resolvePageMessage(extId: String, slotIndex: Int, reqId: String, replyJson: String) {
    if (slotIndex in pageWebViewRefs.indices) {
      if (resolvedPageReplies.size > 500) {
        val it = resolvedPageReplies.keys.iterator()
        var evicted = 0
        while (it.hasNext() && evicted < 150) {
          it.next()
          it.remove()
          evicted++
        }
      }
      resolvedPageReplies[reqId] = replyJson
      val pageJs = broadcastToFramesJs("resolve", extId, reqId, replyJson)
      pageWebViewRefs[slotIndex]?.get()?.let { wv ->
        wv.post { wv.evaluateJavascript(pageJs, null) }
      }
    } else {
      val popJs =
        "window.__userExtResolvePageMsg && window.__userExtResolvePageMsg(${JSONObject.quote(extId)}, ${JSONObject.quote(reqId)}, ${JSONObject.quote(replyJson)});"
      activePopupRef?.get()?.let { (pExtId, pwv) ->
        if (pExtId == extId) {
          pwv.post { pwv.evaluateJavascript(popJs, null) }
        }
      }
      bgWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(popJs, null) } }
      offscreenWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(popJs, null) } }
    }
  }

  private fun buildTabsJsonArray(queryJson: String, callerSlot: Int): String {
    val qObj = runCatching { JSONObject(queryJson) }.getOrNull()
    val wantActive = if (qObj != null && qObj.has("active")) qObj.optBoolean("active") else null
    val wantUrl =
      if (qObj != null && qObj.has("url")) {
        val uArr = qObj.optJSONArray("url")
        if (uArr != null) {
          (0 until uArr.length()).mapNotNull { uArr.optString(it).takeIf { s -> s.isNotBlank() } }
        } else {
          qObj.optString("url").takeIf { it.isNotBlank() }?.let { listOf(it) } ?: emptyList()
        }
      } else {
        emptyList()
      }

    val arr = JSONArray()
    val effectiveActive = if (callerSlot in 0..3) callerSlot else activeSlotIndex
    for (i in pageUrlRefs.indices) {
      val url = pageUrlRefs[i]
      val isActive = i == effectiveActive
      if (wantActive != null && wantActive != isActive) continue
      if (wantUrl.isNotEmpty() && wantUrl.none { pat -> ExtensionRepository.matchGlobPattern(pat, url) }) continue
      arr.put(
        JSONObject().apply {
          put("id", 1000 + i)
          put("windowId", 1)
          put("index", i)
          put("active", isActive)
          put("status", "complete")
          put("url", url)
        }
      )
    }
    return arr.toString()
  }

  private fun performSendToTab(
    extId: String,
    slotIndex: Int,
    reqId: String,
    frameId: Int,
    msgJson: String,
    callerWv: WebView?,
  ) {
    val targetWv = pageWebViewRefs.getOrNull(slotIndex)?.get()
    if (targetWv == null) {
      val evalJs =
        "window.__userExtResolveTabMsg && window.__userExtResolveTabMsg(${JSONObject.quote(reqId)}, 'null');"
      callerWv?.post { callerWv.evaluateJavascript(evalJs, null) }
      return
    }
    if (resolvedTabReplies.size > 200) resolvedTabReplies.clear()
    resolvedTabReplies[reqId] = extId to callerWv
    val js = broadcastToFramesJs("contentMsg", extId, reqId, msgJson, "", frameId)
    targetWv.post { targetWv.evaluateJavascript(js, null) }
  }

  private fun completeTabReply(reqId: String, replyJson: String) {
    if (replyJson == "__NO_HANDLER__") return
    val entry = resolvedTabReplies.remove(reqId) ?: return
    val callerWv = entry.second ?: bgWebViews[entry.first] ?: return
    val js =
      "window.__userExtResolveTabMsg && window.__userExtResolveTabMsg(${JSONObject.quote(reqId)}, ${JSONObject.quote(replyJson)});"
    callerWv.post { callerWv.evaluateJavascript(js, null) }
  }

  private fun performOpenPort(
    extId: String,
    portId: String,
    name: String,
    senderCtx: String,
    slotIndex: Int,
    senderUrl: String,
    frameId: Int,
    targetSlot: Int = -1,
  ) {
    val bgWv = bgWebViews[extId]
    val offWv = offscreenWebViews[extId]
    val targetWv: WebView?
    val targetCtx: String
    if (targetSlot in 0..3) {
      targetWv = pageWebViewRefs.getOrNull(targetSlot)?.get()
      targetCtx = "page"
    } else if (senderCtx == "bg") {
      targetWv = offWv
      targetCtx = "offscreen"
    } else {
      targetWv = bgWv ?: offWv
      targetCtx = if (bgWv != null) "bg" else "offscreen"
    }
    if (targetWv == null) return
    activePorts[portId] = ActivePort(extId, portId, senderCtx, slotIndex, targetCtx, targetSlot)
    val tabUrl = if (slotIndex in pageUrlRefs.indices) pageUrlRefs[slotIndex] else senderUrl
    val senderJson =
      JSONObject()
        .apply {
          put("id", extId)
          if (senderUrl.isNotBlank()) put("url", senderUrl)
          put("frameId", frameId)
          if (slotIndex in 0..3) {
            put(
              "tab",
              JSONObject().apply {
                put("id", 1000 + slotIndex)
                put("windowId", 1)
                put("index", slotIndex)
                put("active", slotIndex == activeSlotIndex)
                put("url", tabUrl)
              },
            )
          }
        }
        .toString()
    val js =
      if (targetSlot in 0..3) {
        broadcastToFramesJs("portConnect", extId, portId, name, senderJson, frameId)
      } else {
        "window.__userExtOnPortConnect && window.__userExtOnPortConnect(${JSONObject.quote(portId)}, ${JSONObject.quote(name)}, ${JSONObject.quote(senderJson)});"
      }
    targetWv.post { targetWv.evaluateJavascript(js, null) }
  }

  private fun performPostPortMsg(extId: String, portId: String, fromCtx: String, msgJson: String) {
    val port = activePorts[portId] ?: return
    val sendToTarget = fromCtx == port.initiatorCtx
    if (sendToTarget) {
      if (port.targetCtx == "page" && port.targetSlot in 0..3) {
        val wv = pageWebViewRefs.getOrNull(port.targetSlot)?.get() ?: return
        val js = broadcastToFramesJs("portMsg", extId, portId, msgJson)
        wv.post { wv.evaluateJavascript(js, null) }
      } else {
        val wv = if (port.targetCtx == "offscreen") offscreenWebViews[extId] else bgWebViews[extId]
        val js = "window.__userExtOnPortMsg && window.__userExtOnPortMsg(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)}, ${JSONObject.quote(msgJson)});"
        wv?.post { wv.evaluateJavascript(js, null) }
      }
    } else {
      if (port.initiatorCtx == "page" && port.initiatorSlot in 0..3) {
        val wv = pageWebViewRefs.getOrNull(port.initiatorSlot)?.get() ?: return
        val js = broadcastToFramesJs("portMsg", extId, portId, msgJson)
        wv.post { wv.evaluateJavascript(js, null) }
      } else {
        val wv =
          when (port.initiatorCtx) {
            "offscreen" -> offscreenWebViews[extId]
            "popup" -> activePopupRef?.get()?.takeIf { it.first == extId }?.second
            else -> bgWebViews[extId]
          }
        val js = "window.__userExtOnPortMsg && window.__userExtOnPortMsg(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)}, ${JSONObject.quote(msgJson)});"
        wv?.post { wv.evaluateJavascript(js, null) }
      }
    }
  }

  private fun performDisconnectPort(extId: String, portId: String, fromCtx: String) {
    val port = activePorts.remove(portId) ?: return
    val sendToTarget = fromCtx == port.initiatorCtx
    if (sendToTarget) {
      if (port.targetCtx == "page" && port.targetSlot in 0..3) {
        pageWebViewRefs.getOrNull(port.targetSlot)?.get()?.let { wv ->
          val js = broadcastToFramesJs("portDisc", extId, portId)
          wv.post { wv.evaluateJavascript(js, null) }
        }
      } else {
        val wv = if (port.targetCtx == "offscreen") offscreenWebViews[extId] else bgWebViews[extId]
        val js = "window.__userExtOnPortDisconnect && window.__userExtOnPortDisconnect(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)});"
        wv?.post { wv.evaluateJavascript(js, null) }
      }
    } else {
      if (port.initiatorCtx == "page" && port.initiatorSlot in 0..3) {
        pageWebViewRefs.getOrNull(port.initiatorSlot)?.get()?.let { wv ->
          val js = broadcastToFramesJs("portDisc", extId, portId)
          wv.post { wv.evaluateJavascript(js, null) }
        }
      } else {
        val wv =
          when (port.initiatorCtx) {
            "offscreen" -> offscreenWebViews[extId]
            "popup" -> activePopupRef?.get()?.takeIf { it.first == extId }?.second
            else -> bgWebViews[extId]
          }
        val js = "window.__userExtOnPortDisconnect && window.__userExtOnPortDisconnect(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)});"
        wv?.post { wv.evaluateJavascript(js, null) }
      }
    }
  }

  inner class UserExtGlobalPageBridge {
    @JavascriptInterface
    fun storageGet(extId: String, keysJson: String): String = performStorageGet(extId, keysJson)

    @JavascriptInterface
    fun storageSet(extId: String, objJson: String) = performStorageSet(extId, objJson)

    @JavascriptInterface
    fun storageRemove(extId: String, keysJson: String) = performStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun storageClear(extId: String) = performStorageClear(extId)

    @JavascriptInterface
    fun sessionStorageGet(extId: String, keysJson: String): String = performSessionGet(extId, keysJson)

    @JavascriptInterface
    fun sessionStorageSet(extId: String, objJson: String) = performSessionSet(extId, objJson)

    @JavascriptInterface
    fun sessionStorageRemove(extId: String, keysJson: String) = performSessionRemove(extId, keysJson)

    @JavascriptInterface
    fun sessionStorageClear(extId: String) = performSessionClear(extId)

    @JavascriptInterface
    fun readExtFileBase64(extId: String, relPath: String): String {
      val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId } ?: return ""
      val bytes = extensionRepo.readExtensionBytes(ext, relPath) ?: return ""
      return Base64.encodeToString(bytes, Base64.NO_WRAP)
    }

    @JavascriptInterface
    fun sendToBackground(
      extId: String,
      slotIndex: Int,
      reqId: String,
      msgJson: String,
      senderUrl: String,
      frameId: Int,
    ) {
      dispatchMessageToBackground(extId, slotIndex, reqId, msgJson, senderUrl, frameId, senderCtx = "page")
    }

    @JavascriptInterface
    fun takeReply(reqId: String): String? = resolvedPageReplies.remove(reqId)

    @JavascriptInterface
    fun replyToTabMsg(reqId: String, replyJson: String) {
      completeTabReply(reqId, replyJson)
    }

    @JavascriptInterface
    fun replyScripting(reqId: String, callerExtId: String, resultJson: String) {
      val callerWv = bgWebViews[callerExtId] ?: offscreenWebViews[callerExtId] ?: return
      val js =
        "window.__userExtScriptingResolve && window.__userExtScriptingResolve(${JSONObject.quote(reqId)}, ${JSONObject.quote(resultJson)});"
      callerWv.post { callerWv.evaluateJavascript(js, null) }
    }

    @JavascriptInterface
    fun queryTabs(callerSlot: Int): String = buildTabsJsonArray("{}", callerSlot)

    @JavascriptInterface
    fun openPort(extId: String, slotIndex: Int, portId: String, name: String, senderUrl: String, frameId: Int) {
      performOpenPort(extId, portId, name, "page", slotIndex, senderUrl, frameId)
    }

    @JavascriptInterface
    fun postPortMsg(extId: String, portId: String, msgJson: String) {
      performPostPortMsg(extId, portId, "page", msgJson)
    }

    @JavascriptInterface
    fun disconnectPort(extId: String, portId: String) {
      performDisconnectPort(extId, portId, "page")
    }

    @JavascriptInterface
    fun tryAcquireSolverLease(slotIndex: Int, leaseMs: Int): Boolean =
      this@ExtensionInjectionHelper.tryAcquireSolverLease(slotIndex, leaseMs)

    @JavascriptInterface
    fun releaseSolverLease(slotIndex: Int) {
      this@ExtensionInjectionHelper.releaseSolverLease(slotIndex)
    }

    @JavascriptInterface
    fun logMsg(slotIndex: Int, extName: String, msg: String) {
      if (msg.isNotBlank()) {
        onExtensionLog?.invoke(if (slotIndex in 0..3) slotIndex else 0, "[Ext:$extName] $msg")
      }
    }
  }

  inner class UserExtBridge(private val extId: String, private val ctxType: String) {
    @JavascriptInterface
    fun storageGet(keysJson: String): String = performStorageGet(extId, keysJson)

    @JavascriptInterface
    fun storageSet(objJson: String) = performStorageSet(extId, objJson)

    @JavascriptInterface
    fun storageRemove(keysJson: String) = performStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun storageClear() = performStorageClear(extId)

    @JavascriptInterface
    fun sessionStorageGet(keysJson: String): String = performSessionGet(extId, keysJson)

    @JavascriptInterface
    fun sessionStorageSet(objJson: String) = performSessionSet(extId, objJson)

    @JavascriptInterface
    fun sessionStorageRemove(keysJson: String) = performSessionRemove(extId, keysJson)

    @JavascriptInterface
    fun sessionStorageClear() = performSessionClear(extId)

    @JavascriptInterface
    fun readAssetText(relPath: String): String {
      val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId } ?: return ""
      return extensionRepo.readExtensionFile(ext, relPath).orEmpty()
    }

    @JavascriptInterface
    fun queryTabs(queryJson: String): String = buildTabsJsonArray(queryJson, -1)

    @JavascriptInterface
    fun sendToBackground(reqId: String, msgJson: String, senderUrl: String, frameId: Int) {
      dispatchMessageToBackground(extId, -1, reqId, msgJson, senderUrl, frameId, senderCtx = ctxType)
    }

    @JavascriptInterface
    fun replyFromBackground(slotIndex: Int, reqId: String, replyJson: String) {
      onWorkerReply(extId, slotIndex, reqId, replyJson)
    }

    @JavascriptInterface
    fun sendToTab(slotIndex: Int, reqId: String, frameId: Int, msgJson: String) {
      val callerWv =
        when (ctxType) {
          "offscreen" -> offscreenWebViews[extId]
          "popup" -> activePopupRef?.get()?.takeIf { it.first == extId }?.second
          else -> bgWebViews[extId]
        }
      performSendToTab(extId, slotIndex, reqId, frameId, msgJson, callerWv)
    }

    @JavascriptInterface
    fun reloadTab(slotIndex: Int) {
      pageWebViewRefs.getOrNull(slotIndex)?.get()?.let { wv ->
        wv.post { wv.reload() }
      }
    }

    @JavascriptInterface
    fun updateTabUrl(slotIndex: Int, url: String) {
      if (url.isBlank()) return
      pageWebViewRefs.getOrNull(slotIndex)?.get()?.let { wv ->
        wv.post { wv.loadUrl(url) }
      }
    }

    @JavascriptInterface
    fun executeScripting(reqId: String, specJson: String) {
      val callerWv =
        when (ctxType) {
          "offscreen" -> offscreenWebViews[extId]
          "popup" -> activePopupRef?.get()?.takeIf { it.first == extId }?.second
          else -> bgWebViews[extId]
        }
      val spec = runCatching { JSONObject(specJson) }.getOrNull()
      val tabId = spec?.optInt("tabId", 1000) ?: 1000
      val slotIndex = (tabId - 1000).coerceIn(0, 3)
      val targetWv = pageWebViewRefs.getOrNull(slotIndex)?.get()
      val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId }
      if (targetWv == null || ext == null) {
        callerWv?.post {
          callerWv.evaluateJavascript(
            "window.__userExtScriptingResolve && window.__userExtScriptingResolve(${JSONObject.quote(reqId)}, '[]');",
            null,
          )
        }
        return
      }
      val allFrames = spec?.optBoolean("allFrames", false) ?: false
      val frameId = spec?.optInt("frameId", 0) ?: 0
      val funcStr = spec?.optString("func").orEmpty()
      val argsJson = spec?.optString("args", "[]").orEmpty().ifBlank { "[]" }
      val filesArr = spec?.optJSONArray("files")
      val cssArr = spec?.optJSONArray("cssFiles")
      val rawCss = spec?.optString("css").orEmpty()

      if (cssArr != null || rawCss.isNotBlank()) {
        val sb = StringBuilder()
        if (rawCss.isNotBlank()) sb.append(rawCss).append("\n")
        if (cssArr != null) {
          for (i in 0 until cssArr.length()) {
            val f = cssArr.optString(i)
            extensionRepo.readExtensionFile(ext, f)?.let { sb.append(it).append("\n") }
          }
        }
        val cssJs =
          """
          (function(){
            var s = document.createElement('style');
            s.textContent = ${JSONObject.quote(sb.toString())};
            (document.head || document.documentElement).appendChild(s);
          })();
          """.trimIndent()
        targetWv.post { targetWv.evaluateJavascript(cssJs, null) }
        callerWv?.post {
          callerWv.evaluateJavascript(
            "window.__userExtScriptingResolve && window.__userExtScriptingResolve(${JSONObject.quote(reqId)}, '[]');",
            null,
          )
        }
        return
      }

      if (filesArr != null && filesArr.length() > 0) {
        val shim = buildExtensionShimJs(ext, ctxType = "page", slotIndex = slotIndex)
        val combined = StringBuilder()
        combined.append(shim).append("\n")
        for (i in 0 until filesArr.length()) {
          val rel = filesArr.optString(i)
          val code = extensionRepo.readExtensionFile(ext, rel).orEmpty()
          combined.append(code).append("\n")
        }
        val payload = combined.toString()
        val js = broadcastToFramesJs("scriptingEval", extId, reqId, payload, "file", if (allFrames) -1 else frameId)
        targetWv.post { targetWv.evaluateJavascript(js, null) }
        callerWv?.post {
          callerWv.evaluateJavascript(
            "window.__userExtScriptingResolve && window.__userExtScriptingResolve(${JSONObject.quote(reqId)}, '[{\"frameId\":0,\"result\":null}]');",
            null,
          )
        }
      } else if (funcStr.isNotBlank()) {
        val js = broadcastToFramesJs("scriptingEval", extId, reqId, funcStr, argsJson, if (allFrames) -1 else frameId)
        targetWv.post { targetWv.evaluateJavascript(js, null) }
      } else {
        callerWv?.post {
          callerWv.evaluateJavascript(
            "window.__userExtScriptingResolve && window.__userExtScriptingResolve(${JSONObject.quote(reqId)}, '[]');",
            null,
          )
        }
      }
    }

    @JavascriptInterface
    fun registerContentScripts(scriptsJson: String) {
      extensionRepo.registerDynamicContentScripts(extId, scriptsJson)
    }

    @JavascriptInterface
    fun unregisterContentScripts(filterJson: String) {
      extensionRepo.unregisterDynamicContentScripts(extId, filterJson)
    }

    @JavascriptInterface
    fun getRegisteredContentScripts(): String = extensionRepo.getRegisteredDynamicContentScriptsJson(extId)

    @JavascriptInterface
    fun updateDnrRules(optsJson: String, sessionOnly: Boolean) {
      extensionRepo.updateDnrRules(extId, optsJson, sessionOnly)
    }

    @JavascriptInterface
    fun getDnrRules(sessionOnly: Boolean): String = extensionRepo.getDnrRulesJson(extId, sessionOnly)

    @JavascriptInterface
    fun enableWebRequest() {
      webRequestEnabledExts[extId] = true
    }

    @JavascriptInterface
    fun createOffscreen(url: String) {
      openOffscreenWebView(extId, url)
    }

    @JavascriptInterface
    fun closeOffscreen() {
      closeOffscreenWebView(extId)
    }

    @JavascriptInterface
    fun hasOffscreen(): Boolean = offscreenWebViews.containsKey(extId)

    @JavascriptInterface
    fun isOffscreenReady(): Boolean = offscreenReadyFlags[extId] == true

    @JavascriptInterface
    fun openPort(portId: String, name: String, senderUrl: String, frameId: Int) {
      performOpenPort(extId, portId, name, ctxType, -1, senderUrl, frameId)
    }

    @JavascriptInterface
    fun openTabPort(portId: String, slotIndex: Int, frameId: Int, name: String, senderUrl: String) {
      performOpenPort(extId, portId, name, ctxType, -1, senderUrl, frameId, targetSlot = slotIndex)
    }

    @JavascriptInterface
    fun postPortMsg(portId: String, msgJson: String) {
      performPostPortMsg(extId, portId, ctxType, msgJson)
    }

    @JavascriptInterface
    fun disconnectPort(portId: String) {
      performDisconnectPort(extId, portId, ctxType)
    }

    @JavascriptInterface
    fun logMsg(msg: String) {
      val name = extensionRepo.extensions.value.firstOrNull { it.id == extId }?.name ?: extId
      if (msg.isNotBlank()) onExtensionLog?.invoke(0, "[Ext:$name] $msg")
    }

    @JavascriptInterface
    fun nativeFetch(reqId: String, url: String, method: String, headersJson: String, body: String, bodyIsBase64: Boolean) {
      scope.launch {
        fetchSemaphore.acquire()
        val callerWv =
          when (ctxType) {
            "offscreen" -> offscreenWebViews[extId]
            "popup" -> activePopupRef?.get()?.takeIf { it.first == extId }?.second
            else -> bgWebViews[extId]
          }
        val resultJson =
          try {
            val hMap = LinkedHashMap<String, String>()
            val obj = runCatching { JSONObject(headersJson) }.getOrNull()
            if (obj != null) {
              val it = obj.keys()
              while (it.hasNext()) {
                val k = it.next()
                hMap[k] = obj.optString(k)
              }
            }
            if (hMap.keys.none { it.equals("User-Agent", ignoreCase = true) }) {
              val ua = slotUserAgents.firstOrNull { it.isNotBlank() }
              if (!ua.isNullOrBlank()) hMap["User-Agent"] = ua
            }
            if (hMap.keys.none { it.equals("Cookie", ignoreCase = true) }) {
              val cookieStr = runCatching { CookieManager.getInstance().getCookie(url) }.getOrNull()
              if (!cookieStr.isNullOrBlank()) hMap["Cookie"] = cookieStr
            }
            extensionRepo.applyDnrHeaderModifications(url, "xmlhttprequest", hMap)
            val rawBodyBytes =
              if (bodyIsBase64 && body.isNotEmpty()) {
                Base64.decode(body, Base64.DEFAULT)
              } else {
                null
              }
            val resp =
              NativeHttpClient.execute(
                url = url,
                method = method,
                headers = hMap,
                body = if (rawBodyBytes != null) "" else body,
                rawBodyBytes = rawBodyBytes,
              )
            val b64 = Base64.encodeToString(resp.bodyBytes, Base64.NO_WRAP)
            JSONObject()
              .apply {
                put("status", resp.status)
                put("statusText", resp.statusText)
                put("finalUrl", resp.finalUrl.ifBlank { url })
                put("bodyText", resp.bodyText)
                put("bodyBase64", b64)
                put("contentType", resp.headers["content-type"] ?: "application/octet-stream")
                put("headers", JSONObject(resp.headers))
              }
              .toString()
          } catch (t: Throwable) {
            JSONObject().apply { put("error", t.message ?: "Fetch failed") }.toString()
          } finally {
            fetchSemaphore.release()
          }
        val evalJs =
          "window.__userExtResolve && window.__userExtResolve(${JSONObject.quote(reqId)}, ${JSONObject.quote(resultJson)});"
        callerWv?.post { callerWv.evaluateJavascript(evalJs, null) }
      }
    }
  }

  private fun parseVal(raw: String): Any {
    val t = raw.trim()
    return runCatching {
      when {
        t == "true" -> true
        t == "false" -> false
        t == "null" -> JSONObject.NULL
        t.startsWith("{") -> JSONObject(t)
        t.startsWith("[") -> JSONArray(t)
        t.startsWith("\"") && t.endsWith("\"") -> JSONObject("{\"v\":$t}").getString("v")
        t.toLongOrNull() != null -> t.toLong()
        t.toDoubleOrNull() != null -> t.toDouble()
        else -> t
      }
    }.getOrDefault(t)
  }

  private fun guessMimeType(path: String): String {
    val lower = path.lowercase(Locale.US)
    return when {
      lower.endsWith(".js") || lower.endsWith(".mjs") -> "application/javascript"
      lower.endsWith(".html") || lower.endsWith(".htm") -> "text/html"
      lower.endsWith(".css") -> "text/css"
      lower.endsWith(".json") -> "application/json"
      lower.endsWith(".wasm") -> "application/wasm"
      lower.endsWith(".ort") || lower.endsWith(".onnx") || lower.endsWith(".bin") || lower.endsWith(".tflite") -> "application/octet-stream"
      lower.endsWith(".png") -> "image/png"
      lower.endsWith(".jpg") || lower.endsWith(".jpeg") -> "image/jpeg"
      lower.endsWith(".gif") -> "image/gif"
      lower.endsWith(".svg") -> "image/svg+xml"
      lower.endsWith(".webp") -> "image/webp"
      lower.endsWith(".mp3") -> "audio/mpeg"
      lower.endsWith(".wav") -> "audio/wav"
      lower.endsWith(".woff2") -> "font/woff2"
      lower.endsWith(".woff") -> "font/woff"
      lower.endsWith(".ttf") -> "font/ttf"
      lower.endsWith(".txt") -> "text/plain"
      else -> "application/octet-stream"
    }
  }

  private fun buildExtensionShimJs(
    ext: InstalledExtension,
    ctxType: String,
    slotIndex: Int,
  ): String {
    val extId = ext.id
    val isBgLike = ctxType == "bg" || ctxType == "offscreen"
    val safeSuffix = extId.replace("-", "_")
    val manifestObj =
      JSONObject().apply {
        put("manifest_version", 3)
        put("name", ext.name)
        put("version", ext.version)
        put("description", ext.description)
      }

    return """
      (function(){
        var EXT_ID = ${JSONObject.quote(extId)};
        var EXT_NAME = ${JSONObject.quote(ext.name)};
        var EXT_VER = ${JSONObject.quote(ext.version)};
        var CTX_TYPE = ${JSONObject.quote(ctxType)};
        var SLOT_IDX = $slotIndex;
        if (window['__userExtShim_' + EXT_ID]) return;
        window['__userExtShim_' + EXT_ID] = true;

        var MY_FRAME_ID = (window === window.top)
          ? 0
          : (window.__metaExtFrameId || (window.__metaExtFrameId = Math.floor(Math.random() * 899999) + 100000));

        var B = window.__UserExtBridge;
        var G = window.__UserExtGlobalBridge;

        // Cap ORT/WASM thread count inside extension background/offscreen/bframe contexts (numThreads = ceil(2/2) = 1)
        // so 4 tabs don't spawn 16 pthread workers or spike RAM/GPU, while keeping real anchor/page fingerprinting intact.
        var __isSolverBframe = (typeof location !== 'undefined') && /\/recaptcha\/(api2|enterprise)\/bframe/i.test(location.pathname || '');
        if (CTX_TYPE !== 'page' || __isSolverBframe) {
          try {
            Object.defineProperty(navigator, 'hardwareConcurrency', {
              get: function() { return 2; },
              configurable: true
            });
          } catch(_){}
        }
        if (__isSolverBframe && G && typeof G.releaseSolverLease === 'function' && !window['__userExtLeaseHooks_' + SLOT_IDX]) {
          window['__userExtLeaseHooks_' + SLOT_IDX] = true;
          try {
            document.addEventListener('click', function(ev) {
              var t = ev && ev.target;
              if (t && t.closest && t.closest('#recaptcha-verify-button, #recaptcha-reload-button')) {
                setTimeout(function() {
                  try { G.releaseSolverLease(SLOT_IDX); } catch(_){}
                }, 40);
              }
            }, true);
            window.addEventListener('pagehide', function() {
              try { G.releaseSolverLease(SLOT_IDX); } catch(_){}
            });
          } catch(_){}
        }

        if (!window['__userExtErrHook_' + EXT_ID]) {
          window['__userExtErrHook_' + EXT_ID] = true;
          var reportErr = function(msg) {
            try {
              if (B && B.logMsg) B.logMsg(String(msg));
              else if (G && G.logMsg) G.logMsg(SLOT_IDX, EXT_NAME, String(msg));
            } catch(e){}
          };
          window.addEventListener('error', function(ev) {
            if (ev && ev.message) reportErr('JS error: ' + ev.message);
          });
          window.addEventListener('unhandledrejection', function(ev) {
            var reason = ev && ev.reason;
            if (reason) reportErr('Promise error: ' + (reason.message || reason));
          });
        }

        var listeners = [];
        var portListeners = [];
        var installedListeners = [];
        var storageListeners = [];
        var alarmListeners = [];
        var tabUpdatedListeners = [];
        var webRequestBeforeListeners = [];
        var webRequestHeadersListeners = [];
        var webRequestCompletedListeners = [];
        var pendingFetch = {};
        var pendingMsgs = {};
        var pendingTabMsgs = {};
        var pendingScripts = {};
        var localPorts = {};
        var activeAlarms = {};
        var alarmTimers = {};
        var memSessionStore = {};
        var seq = 1;

        var makePortObj = function(portId, name, senderInfo) {
          var pMsgListeners = [];
          var pDiscListeners = [];
          var disconnected = false;
          var pObj = {
            name: name || 'port',
            sender: senderInfo || undefined,
            postMessage: function(m) {
              if (disconnected) return;
              var mJson = JSON.stringify(m === undefined ? null : m);
              if (B && B.postPortMsg) B.postPortMsg(portId, mJson);
              else if (G && G.postPortMsg) G.postPortMsg(EXT_ID, portId, mJson);
            },
            disconnect: function() {
              if (disconnected) return;
              disconnected = true;
              delete localPorts[portId];
              if (B && B.disconnectPort) B.disconnectPort(portId);
              else if (G && G.disconnectPort) G.disconnectPort(EXT_ID, portId);
            },
            onMessage: {
              addListener: function(fn){ if (typeof fn === 'function') pMsgListeners.push(fn); },
              removeListener: function(fn){ pMsgListeners = pMsgListeners.filter(function(x){ return x !== fn; }); }
            },
            onDisconnect: {
              addListener: function(fn){ if (typeof fn === 'function') pDiscListeners.push(fn); },
              removeListener: function(fn){ pDiscListeners = pDiscListeners.filter(function(x){ return x !== fn; }); }
            },
            __deliverMsg: function(m) {
              for (var i = 0; i < pMsgListeners.length; i++) {
                try { pMsgListeners[i](m, pObj); } catch(_){}
              }
            },
            __deliverDisconnect: function() {
              if (disconnected) return;
              disconnected = true;
              delete localPorts[portId];
              for (var i = 0; i < pDiscListeners.length; i++) {
                try { pDiscListeners[i](pObj); } catch(_){}
              }
            }
          };
          localPorts[portId] = pObj;
          return pObj;
        };

        var prevOnPortConnect = window.__userExtOnPortConnect;
        window.__userExtOnPortConnect = function(portId, name, senderJson) {
          var s = undefined;
          try { s = senderJson ? JSON.parse(senderJson) : undefined; } catch(_){}
          var p = makePortObj(portId, name, s);
          for (var i = 0; i < portListeners.length; i++) {
            try { portListeners[i](p); } catch(_){}
          }
          if (typeof prevOnPortConnect === 'function') prevOnPortConnect(portId, name, senderJson);
        };

        var prevOnPortMsg = window.__userExtOnPortMsg;
        window.__userExtOnPortMsg = function(targetExtId, portId, msgJson) {
          if (targetExtId === EXT_ID && localPorts[portId]) {
            try {
              var m = (msgJson === undefined || msgJson === '' || msgJson === 'null') ? null : JSON.parse(msgJson);
              localPorts[portId].__deliverMsg(m);
            } catch(_){}
            return;
          }
          if (typeof prevOnPortMsg === 'function') prevOnPortMsg(targetExtId, portId, msgJson);
        };

        var prevOnPortDisc = window.__userExtOnPortDisconnect;
        window.__userExtOnPortDisconnect = function(targetExtId, portId) {
          if (targetExtId === EXT_ID && localPorts[portId]) {
            localPorts[portId].__deliverDisconnect();
            return;
          }
          if (typeof prevOnPortDisc === 'function') prevOnPortDisc(targetExtId, portId);
        };

        var prevResolvePage = window.__userExtResolvePageMsg;
        window.__userExtResolvePageMsg = function(targetExtId, reqId, replyJson) {
          if (targetExtId === EXT_ID && pendingMsgs[reqId]) {
            var cb = pendingMsgs[reqId];
            delete pendingMsgs[reqId];
            try {
              var parsed = (replyJson === undefined || replyJson === '' || replyJson === 'null') ? undefined : JSON.parse(replyJson);
              cb(parsed);
            } catch(e){ cb(undefined); }
            return;
          }
          if (typeof prevResolvePage === 'function') prevResolvePage(targetExtId, reqId, replyJson);
        };

        var prevResolveTabMsg = window.__userExtResolveTabMsg;
        window.__userExtResolveTabMsg = function(reqId, replyJson) {
          if (pendingTabMsgs[reqId]) {
            var cb = pendingTabMsgs[reqId];
            delete pendingTabMsgs[reqId];
            try {
              var parsed = (replyJson === undefined || replyJson === '' || replyJson === 'null') ? undefined : JSON.parse(replyJson);
              cb(parsed);
            } catch(e){ cb(undefined); }
            return;
          }
          if (typeof prevResolveTabMsg === 'function') prevResolveTabMsg(reqId, replyJson);
        };

        var prevScriptingResolve = window.__userExtScriptingResolve;
        window.__userExtScriptingResolve = function(reqId, resJson) {
          if (pendingScripts[reqId]) {
            var cb = pendingScripts[reqId];
            delete pendingScripts[reqId];
            try { cb(JSON.parse(resJson || '[]')); } catch(e){ cb([]); }
            return;
          }
          if (typeof prevScriptingResolve === 'function') prevScriptingResolve(reqId, resJson);
        };

        var prevNotifyTabUpdated = window.__userExtNotifyTabUpdated;
        window.__userExtNotifyTabUpdated = function(tabId, changeInfoJson, tabJson) {
          try {
            var ch = JSON.parse(changeInfoJson || '{}');
            var t = JSON.parse(tabJson || '{}');
            for (var i = 0; i < tabUpdatedListeners.length; i++) {
              try { tabUpdatedListeners[i](tabId, ch, t); } catch(_){}
            }
          } catch(_){}
          if (typeof prevNotifyTabUpdated === 'function') prevNotifyTabUpdated(tabId, changeInfoJson, tabJson);
        };

        var prevNotifyWebRequest = window.__userExtNotifyWebRequest;
        window.__userExtNotifyWebRequest = function(phase, detailsJson) {
          try {
            var d = JSON.parse(detailsJson || '{}');
            var arr = phase === 'onBeforeRequest'
              ? webRequestBeforeListeners
              : (phase === 'onHeadersReceived' ? webRequestHeadersListeners : webRequestCompletedListeners);
            for (var i = 0; i < arr.length; i++) {
              try { arr[i](d); } catch(_){}
            }
          } catch(_){}
          if (typeof prevNotifyWebRequest === 'function') prevNotifyWebRequest(phase, detailsJson);
        };

        var prevStorageChanged = window.__userExtNotifyStorageChanged;
        window.__userExtNotifyStorageChanged = function(targetExtId, changesJson) {
          if (targetExtId === EXT_ID) {
            try {
              var ch = JSON.parse(changesJson || '{}');
              for (var i = 0; i < storageListeners.length; i++) {
                try { storageListeners[i](ch, 'local'); } catch(e){}
              }
            } catch(e){}
          }
          if (typeof prevStorageChanged === 'function') prevStorageChanged(targetExtId, changesJson);
        };

        var runContentListeners = function(reqId, msgJson, targetFrameId) {
          if (targetFrameId > 0 && MY_FRAME_ID !== targetFrameId) return;
          try {
            var msg = JSON.parse(msgJson || '{}');
            var replied = false;
            var reply = function(val) {
              if (replied) return;
              replied = true;
              if (reqId && G && G.replyToTabMsg) {
                G.replyToTabMsg(reqId, val === undefined ? 'null' : JSON.stringify(val));
              }
            };
            var anyAsync = false;
            var promises = [];
            for (var i = 0; i < listeners.length; i++) {
              try {
                var r = listeners[i](msg, { id: EXT_ID, url: location.href, frameId: MY_FRAME_ID }, reply);
                if (r === true) anyAsync = true;
                else if (r && typeof r.then === 'function') {
                  anyAsync = true;
                  promises.push(Promise.resolve(r).then(function(v){ if (v !== undefined && !replied) reply(v); }, function(){}));
                }
              } catch(e){}
            }
            if (promises.length > 0) {
              Promise.all(promises).then(function(){
                if (!replied && (targetFrameId > 0 || MY_FRAME_ID === 0)) reply(undefined);
              });
            } else if (!anyAsync && !replied) {
              if (targetFrameId > 0 && MY_FRAME_ID === targetFrameId) {
                setTimeout(function(){ if (!replied) reply(undefined); }, 25);
              } else if (targetFrameId === 0 && MY_FRAME_ID === 0) {
                var waitMs = (window.frames && window.frames.length > 0) ? 500 : 25;
                setTimeout(function(){ if (!replied) reply(undefined); }, waitMs);
              }
            }
          } catch(e){}
        };

        var runScriptingEval = function(reqId, funcOrCode, argsOrKind, targetFrameId) {
          if (targetFrameId > 0 && MY_FRAME_ID !== targetFrameId) return;
          if (targetFrameId === 0 && MY_FRAME_ID !== 0) return;
          var canReplyFrame = (targetFrameId > 0 && MY_FRAME_ID === targetFrameId) || (targetFrameId <= 0 && MY_FRAME_ID === 0);
          try {
            if (argsOrKind === 'file') {
              (0, eval)(funcOrCode);
            } else {
              var fn = (0, eval)('(' + funcOrCode + ')');
              var args = JSON.parse(argsOrKind || '[]');
              Promise.resolve(fn.apply(null, args)).then(function(res){
                if (canReplyFrame && G && G.replyScripting) {
                  G.replyScripting(reqId, EXT_ID, JSON.stringify([{ frameId: MY_FRAME_ID, result: res === undefined ? null : res }]));
                }
              }, function(){
                if (canReplyFrame && G && G.replyScripting) {
                  G.replyScripting(reqId, EXT_ID, JSON.stringify([{ frameId: MY_FRAME_ID, result: null }]));
                }
              });
            }
          } catch(e){
            if (canReplyFrame && argsOrKind !== 'file' && G && G.replyScripting) {
              G.replyScripting(reqId, EXT_ID, JSON.stringify([{ frameId: MY_FRAME_ID, result: null }]));
            }
          }
        };

        var prevDispatchContent = window.__userExtDispatchToContent;
        window.__userExtDispatchToContent = function(targetExtId, reqId, msgJson, targetFrameId) {
          if (targetExtId === EXT_ID) {
            runContentListeners(reqId, msgJson, Number(targetFrameId) || 0);
          }
          if (typeof prevDispatchContent === 'function') prevDispatchContent(targetExtId, reqId, msgJson, targetFrameId);
        };

        var prevRunScripting = window.__userExtRunScripting;
        window.__userExtRunScripting = function(targetExtId, reqId, funcOrCode, argsOrKind, targetFrameId) {
          if (targetExtId === EXT_ID) {
            runScriptingEval(reqId, funcOrCode, argsOrKind, Number(targetFrameId) || 0);
          }
          if (typeof prevRunScripting === 'function') prevRunScripting(targetExtId, reqId, funcOrCode, argsOrKind, targetFrameId);
        };

        if (!window['__metaExtMsgRelay_' + EXT_ID]) {
          window['__metaExtMsgRelay_' + EXT_ID] = true;
          window.addEventListener('message', function(ev) {
            var d = ev && ev.data;
            if (!d || !d.__metaExtForward || d.extId !== EXT_ID) return;
            if (d.__metaExtForward === 'resolve' && pendingMsgs[d.a]) {
              var cb = pendingMsgs[d.a];
              delete pendingMsgs[d.a];
              try {
                var parsed = (d.b === undefined || d.b === '' || d.b === 'null') ? undefined : JSON.parse(d.b);
                cb(parsed);
              } catch(e){ cb(undefined); }
            } else if (d.__metaExtForward === 'storage') {
              try {
                var ch = JSON.parse(d.a || '{}');
                for (var i = 0; i < storageListeners.length; i++) {
                  try { storageListeners[i](ch, 'local'); } catch(e){}
                }
              } catch(e){}
            } else if (d.__metaExtForward === 'contentMsg') {
              runContentListeners(d.a, d.b, Number(d.frameId) || 0);
            } else if (d.__metaExtForward === 'scriptingEval') {
              runScriptingEval(d.a, d.b, d.c, Number(d.frameId) || 0);
            } else if (d.__metaExtForward === 'portConnect') {
              var targetF = Number(d.frameId) || 0;
              if (targetF <= 0 || MY_FRAME_ID === targetF) {
                var s = undefined;
                try { s = d.c ? JSON.parse(d.c) : undefined; } catch(_){}
                var p = makePortObj(d.a, d.b, s);
                for (var pIdx = 0; pIdx < portListeners.length; pIdx++) {
                  try { portListeners[pIdx](p); } catch(_){}
                }
              }
            } else if (d.__metaExtForward === 'portMsg' && localPorts[d.a]) {
              try {
                var pm = (d.b === undefined || d.b === '' || d.b === 'null') ? null : JSON.parse(d.b);
                localPorts[d.a].__deliverMsg(pm);
              } catch(_){}
            } else if (d.__metaExtForward === 'portDisc' && localPorts[d.a]) {
              localPorts[d.a].__deliverDisconnect();
            }
            for (var k = 0; k < window.frames.length; k++) {
              try { window.frames[k].postMessage(d, '*'); } catch(e){}
            }
          });
        }

        window.__userExtResolve = function(id, json) {
          var cb = pendingFetch[id];
          if (!cb) return;
          delete pendingFetch[id];
          var d = JSON.parse(json);
          if (d.error) cb.reject(new Error(d.error));
          else cb.resolve(d);
        };

        window.__userExtDispatch = function(reqId, fromSlot, msgJson, retryAttempt, senderUrl, frameId, tabUrl) {
          var msg = JSON.parse(msgJson || "{}");
          var replied = false;
          var sendResponse = function(reply) {
            if (replied) return;
            replied = true;
            if (B && typeof B.replyFromBackground === 'function') {
              var outJson = reply === undefined ? 'null' : JSON.stringify(reply);
              B.replyFromBackground(Number(fromSlot), String(reqId), outJson);
            }
          };
          if (listeners.length === 0 && !retryAttempt) {
            setTimeout(function() {
              window.__userExtDispatch(reqId, fromSlot, msgJson, true, senderUrl, frameId, tabUrl);
            }, 150);
            return;
          }
          var sUrl = String(senderUrl || '');
          var sOrigin = '';
          try { if (sUrl) sOrigin = new URL(sUrl).origin; } catch(_){}
          var senderObj = {
            id: EXT_ID,
            frameId: Number(frameId) || 0
          };
          if (sUrl) senderObj.url = sUrl;
          if (sOrigin) senderObj.origin = sOrigin;
          if (Number(fromSlot) >= 0) {
            senderObj.tab = {
              id: Number(fromSlot) + 1000,
              windowId: 1,
              index: Number(fromSlot),
              active: true,
              url: String(tabUrl || sUrl || '')
            };
          }

          var anyAsync = false;
          var promises = [];
          for (var i = 0; i < listeners.length; i++) {
            try {
              var r = listeners[i](msg, senderObj, sendResponse);
              if (r === true) {
                anyAsync = true;
              } else if (r && typeof r.then === 'function') {
                anyAsync = true;
                promises.push(Promise.resolve(r).then(function(val){
                  if (val !== undefined && !replied) sendResponse(val);
                }, function(){}));
              }
            } catch(e){
              if (B && B.logMsg) B.logMsg('onMessage err: ' + (e && e.message || e));
            }
          }
          if (promises.length > 0) {
            Promise.all(promises).then(function(){
              if (!replied) {
                replied = true;
                if (B && B.replyFromBackground) B.replyFromBackground(Number(fromSlot), String(reqId), '__NO_HANDLER__');
              }
            });
          } else if (!anyAsync && !replied) {
            replied = true;
            if (B && B.replyFromBackground) {
              B.replyFromBackground(Number(fromSlot), String(reqId), '__NO_HANDLER__');
            }
          }
        };

        if (${if (isBgLike) "true" else "false"} && typeof window.importScripts !== 'function') {
          window.importScripts = function() {
            for (var i = 0; i < arguments.length; i++) {
              var p = String(arguments[i] || '');
              var u = p.indexOf('://') >= 0 ? p : ('https://ext-' + EXT_ID + '.local/' + p.replace(/^\/+/, ''));
              var xhr = new XMLHttpRequest();
              xhr.open('GET', u, false);
              xhr.send(null);
              if (xhr.status >= 200 && xhr.status < 400 && xhr.responseText) {
                (0, eval)(xhr.responseText);
              }
            }
          };
        }

        // Wrap blob Worker creation in content scripts so ONNX/TFJS relative URLs & WASM paths resolve against ext-<id>.local
        if (typeof window.Worker === 'function' && location.origin !== ('https://ext-' + EXT_ID + '.local')) {
          var OrigWorker = window.Worker;
          window.Worker = function(scriptURL, options) {
            var u = typeof scriptURL === 'string' ? scriptURL : String(scriptURL || '');
            if (u.indexOf('https://ext-' + EXT_ID + '.local/') === 0) {
              try {
                var xhr = new XMLHttpRequest();
                xhr.open('GET', u, false);
                xhr.send(null);
                if (xhr.status >= 200 && xhr.status < 400 && xhr.responseText) {
                  var workerBase = u.substring(0, u.lastIndexOf('/') + 1);
                  var srcText = xhr.responseText;
                  if (options && options.type === 'module') {
                    srcText = srcText.replace(
                      /(from\s+['"]|import\s+['"])(\.[^'"]+)['"]/g,
                      function(_, pre, rel) {
                        try { return pre + new URL(rel, workerBase).href + '"'; } catch(e){ return _; }
                      }
                    );
                  }
                  var bootstrap =
                    '(function(){\n' +
                    '  var __wBase = ' + JSON.stringify(workerBase) + ';\n' +
                    '  try { Object.defineProperty(navigator, "hardwareConcurrency", { get: function(){ return 2; }, configurable: true }); } catch(_){}\n' +
                    '  var __resUrl = function(x){\n' +
                    '    if (typeof x !== "string") return x;\n' +
                    '    if (/^(https?:|blob:|data:)/i.test(x)) return x;\n' +
                    '    try { return new URL(x, __wBase).href; } catch(_) { return __wBase + x.replace(/^\\/+/, ""); }\n' +
                    '  };\n' +
                    '  if (typeof fetch === "function") {\n' +
                    '    var __oFetch = fetch;\n' +
                    '    self.fetch = function(input, init) {\n' +
                    '      if (typeof input === "string") input = __resUrl(input);\n' +
                    '      return __oFetch(input, init);\n' +
                    '    };\n' +
                    '  }\n' +
                    '  if (typeof XMLHttpRequest === "function") {\n' +
                    '    var __oOpen = XMLHttpRequest.prototype.open;\n' +
                    '    XMLHttpRequest.prototype.open = function(m, url) {\n' +
                    '      var args = Array.prototype.slice.call(arguments);\n' +
                    '      args[1] = __resUrl(url);\n' +
                    '      return __oOpen.apply(this, args);\n' +
                    '    };\n' +
                    '  }\n' +
                    '  if (typeof importScripts === "function") {\n' +
                    '    var __oImp = importScripts;\n' +
                    '    self.importScripts = function() {\n' +
                    '      var mapped = Array.prototype.map.call(arguments, __resUrl);\n' +
                    '      return __oImp.apply(self, mapped);\n' +
                    '    };\n' +
                    '  }\n' +
                    '})();\n';
                  var blobUrl = URL.createObjectURL(new Blob([bootstrap + srcText], { type: 'application/javascript' }));
                  return new OrigWorker(blobUrl, options);
                }
              } catch(e){}
            }
            return new OrigWorker(scriptURL, options);
          };
          window.Worker.prototype = OrigWorker.prototype;
        }

        if (${if (ctxType == "page") "true" else "false"} && G && typeof window.fetch === 'function') {
          var __pageOrigFetch = window.fetch;
          var __extOriginPrefix = 'https://ext-' + EXT_ID + '.local/';
          var __waitSolverLease = function() {
            if (!__isSolverBframe || !G.tryAcquireSolverLease) return Promise.resolve();
            return new Promise(function(resolve) {
              var deadlineAt = Date.now() + 24000;
              var attempt = function() {
                try {
                  if (G.tryAcquireSolverLease(SLOT_IDX, 18000) || Date.now() >= deadlineAt) {
                    resolve();
                    return;
                  }
                } catch(_) {
                  resolve();
                  return;
                }
                setTimeout(attempt, 120);
              };
              attempt();
            });
          };
          var __readExtFallback = function(rel) {
            if (!G.readExtFileBase64) return Promise.reject(new Error('No extension asset fallback'));
            var b64 = G.readExtFileBase64(EXT_ID, rel);
            if (!b64) return Promise.reject(new Error('Extension asset not found: ' + rel));
            var bin = atob(b64);
            var arr = new Uint8Array(bin.length);
            for (var bi = 0; bi < bin.length; bi++) arr[bi] = bin.charCodeAt(bi);
            var lowRel = rel.toLowerCase().split('?')[0];
            var cType = lowRel.endsWith('.json') ? 'application/json' : (lowRel.endsWith('.wasm') ? 'application/wasm' : (lowRel.endsWith('.js') || lowRel.endsWith('.mjs') ? 'application/javascript' : 'application/octet-stream'));
            return Promise.resolve(new Response(arr.buffer, { status: 200, statusText: 'OK', headers: { 'Content-Type': cType } }));
          };
          window.fetch = function(input, init) {
            var u = typeof input === 'string' ? input : (input && input.url ? String(input.url) : '');
            if (u.indexOf(__extOriginPrefix) === 0) {
              var rel = u.slice(__extOriginPrefix.length);
              var lowPath = rel.toLowerCase().split('?')[0];
              var isHeavyModel = lowPath.endsWith('.ort') || lowPath.endsWith('.onnx') || lowPath.endsWith('.tflite');
              var runFetch = function() {
                return __pageOrigFetch.call(window, u, init).then(function(resp) {
                  if (resp && resp.ok) return resp;
                  return __readExtFallback(rel);
                }, function() {
                  return __readExtFallback(rel);
                });
              };
              if (isHeavyModel && __isSolverBframe) {
                return __waitSolverLease().then(runFetch);
              }
              return runFetch();
            }
            return __pageOrigFetch.apply(window, arguments);
          };
        }

        if (${if (ctxType != "page") "true" else "false"} && B) {
          self.clients = self.clients || {
            matchAll: function(){ return Promise.resolve([]); },
            claim: function(){ return Promise.resolve(); }
          };
          self.skipWaiting = self.skipWaiting || function(){ return Promise.resolve(); };

          var extractHeadersObj = function(hdrs) {
            var out = {};
            if (!hdrs) return out;
            try {
              if (typeof Headers !== 'undefined' && hdrs instanceof Headers) {
                hdrs.forEach(function(v, k){ out[k] = v; });
              } else if (Array.isArray(hdrs)) {
                for (var i = 0; i < hdrs.length; i++) {
                  if (hdrs[i] && hdrs[i].length >= 2) out[hdrs[i][0]] = hdrs[i][1];
                }
              } else if (typeof hdrs === 'object') {
                var ks = Object.keys(hdrs);
                for (var j = 0; j < ks.length; j++) out[ks[j]] = hdrs[ks[j]];
              }
            } catch(e){}
            return out;
          };

          var bytesToBase64 = function(bytes) {
            var bin = '';
            for (var i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
            return btoa(bin);
          };

          var makeResponseObj = function(u, r) {
            var toBytes = function() {
              var bin = atob(r.bodyBase64 || '');
              var arr = new Uint8Array(bin.length);
              for (var i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
              return arr;
            };
            var respHeaders = r.headers || {};
            var headersObj = {
              get: function(name){ return respHeaders[String(name || '').toLowerCase()] || null; },
              has: function(name){ return Object.prototype.hasOwnProperty.call(respHeaders, String(name || '').toLowerCase()); },
              entries: function(){ return Object.entries(respHeaders)[Symbol.iterator](); },
              keys: function(){ return Object.keys(respHeaders)[Symbol.iterator](); },
              values: function(){ return Object.values(respHeaders)[Symbol.iterator](); },
              forEach: function(cb){ Object.keys(respHeaders).forEach(function(k){ cb(respHeaders[k], k, headersObj); }); }
            };
            var bodyUsed = false;
            var makeStream = function() {
              if (typeof ReadableStream === 'undefined') return null;
              return new ReadableStream({
                start: function(controller) {
                  var bytes = toBytes();
                  if (bytes.length > 0) controller.enqueue(bytes);
                  controller.close();
                }
              });
            };
            return {
              ok: r.status >= 200 && r.status < 300,
              status: r.status,
              statusText: r.statusText || '',
              url: r.finalUrl || u,
              redirected: Boolean(r.finalUrl && r.finalUrl !== u),
              type: 'cors',
              get bodyUsed(){ return bodyUsed; },
              get body(){ return makeStream(); },
              headers: headersObj,
              clone: function(){ return makeResponseObj(u, r); },
              text: function(){
                bodyUsed = true;
                if (r.bodyText) return Promise.resolve(r.bodyText);
                try { return Promise.resolve(new TextDecoder('utf-8').decode(toBytes())); } catch(e){ return Promise.resolve(''); }
              },
              json: function(){
                bodyUsed = true;
                var txt = r.bodyText || new TextDecoder('utf-8').decode(toBytes());
                return Promise.resolve(JSON.parse(txt));
              },
              arrayBuffer: function(){ bodyUsed = true; return Promise.resolve(toBytes().buffer); },
              blob: function(){ bodyUsed = true; return Promise.resolve(new Blob([toBytes()], { type: r.contentType || 'application/octet-stream' })); }
            };
          };

          var encodeMultipartFormData = function(fd) {
            var boundary = '----MetaExtFormBoundary' + Math.random().toString(36).slice(2) + Date.now();
            var enc = new TextEncoder();
            var entries = [];
            fd.forEach(function(val, key){ entries.push([key, val]); });
            return Promise.all(entries.map(function(pair){
              var k = pair[0];
              var v = pair[1];
              if (typeof Blob !== 'undefined' && v instanceof Blob) {
                var fname = v.name || 'blob';
                var ctype = v.type || 'application/octet-stream';
                var hdr = enc.encode('--' + boundary + '\r\nContent-Disposition: form-data; name="' + k + '"; filename="' + fname + '"\r\nContent-Type: ' + ctype + '\r\n\r\n');
                return v.arrayBuffer().then(function(buf){
                  return [hdr, new Uint8Array(buf), enc.encode('\r\n')];
                });
              }
              return Promise.resolve([enc.encode('--' + boundary + '\r\nContent-Disposition: form-data; name="' + k + '"\r\n\r\n' + String(v) + '\r\n')]);
            })).then(function(chunkGroups){
              var parts = [];
              var total = 0;
              chunkGroups.forEach(function(g){
                g.forEach(function(arr){ parts.push(arr); total += arr.length; });
              });
              var tail = enc.encode('--' + boundary + '--\r\n');
              parts.push(tail);
              total += tail.length;
              var merged = new Uint8Array(total);
              var off = 0;
              parts.forEach(function(arr){ merged.set(arr, off); off += arr.length; });
              return { contentType: 'multipart/form-data; boundary=' + boundary, b64: bytesToBase64(merged) };
            });
          };

          var origFetch = window.fetch;
          window.fetch = function(url, init) {
            var reqObj = (typeof Request !== 'undefined' && url instanceof Request) ? url : null;
            var u = typeof url === 'string' ? url : (reqObj ? reqObj.url : (url && url.href ? String(url.href) : ''));
            if (!u.startsWith('http') || u.startsWith('https://ext-' + EXT_ID + '.local/')) {
              return origFetch(url, init);
            }
            var method = (init && init.method) || (reqObj && reqObj.method) || 'GET';
            var mergedHeaders = Object.assign(
              extractHeadersObj(reqObj && reqObj.headers),
              extractHeadersObj(init && init.headers)
            );
            var sendWithBody = function(bodyVal, isB64) {
              return new Promise(function(res, rej) {
                var id = 'uf_${safeSuffix}_' + (seq++);
                pendingFetch[id] = {
                  resolve: function(r) { res(makeResponseObj(u, r)); },
                  reject: rej
                };
                B.nativeFetch(id, u, method, JSON.stringify(mergedHeaders), bodyVal, Boolean(isB64));
              });
            };

            var rawBody = init ? init.body : undefined;
            if (rawBody !== undefined && rawBody !== null) {
              if (typeof rawBody === 'string') return sendWithBody(rawBody, false);
              if (typeof URLSearchParams !== 'undefined' && rawBody instanceof URLSearchParams) {
                if (!Object.keys(mergedHeaders).some(function(k){ return k.toLowerCase() === 'content-type'; })) {
                  mergedHeaders['Content-Type'] = 'application/x-www-form-urlencoded;charset=UTF-8';
                }
                return sendWithBody(rawBody.toString(), false);
              }
              if (typeof FormData !== 'undefined' && rawBody instanceof FormData) {
                Object.keys(mergedHeaders).forEach(function(k){
                  if (k.toLowerCase() === 'content-type') delete mergedHeaders[k];
                });
                return encodeMultipartFormData(rawBody).then(function(mp){
                  mergedHeaders['Content-Type'] = mp.contentType;
                  return sendWithBody(mp.b64, true);
                });
              }
              if (rawBody instanceof ArrayBuffer) return sendWithBody(bytesToBase64(new Uint8Array(rawBody)), true);
              if (ArrayBuffer.isView(rawBody)) return sendWithBody(bytesToBase64(new Uint8Array(rawBody.buffer, rawBody.byteOffset, rawBody.byteLength)), true);
              if (typeof Blob !== 'undefined' && rawBody instanceof Blob) {
                return rawBody.arrayBuffer().then(function(buf){
                  return sendWithBody(bytesToBase64(new Uint8Array(buf)), true);
                });
              }
              return sendWithBody(String(rawBody), false);
            }
            if (reqObj && method !== 'GET' && method !== 'HEAD') {
              return reqObj.clone().arrayBuffer().then(function(buf){
                var bytes = new Uint8Array(buf);
                return bytes.length > 0 ? sendWithBody(bytesToBase64(bytes), true) : sendWithBody('', false);
              }, function(){
                return sendWithBody('', false);
              });
            }
            return sendWithBody('', false);
          };

          // CORS-bypass XMLHttpRequest proxy in bg/offscreen/popup so Axios or legacy XHR captcha solvers work
          if (typeof window.XMLHttpRequest === 'function' && !window.XMLHttpRequest.__isMetaExtXhrProxy) {
            var OrigXhr = window.XMLHttpRequest;
            var ProxyXhr = function() {
              var xhr = new OrigXhr();
              var useNative = false;
              var reqMethod = 'GET';
              var reqUrl = '';
              var reqHeaders = {};
              var stateObj = { readyState: 0, status: 0, statusText: '', responseText: '', response: null, responseURL: '', headers: {} };
              var nativeListeners = {};
              var emit = function(evName) {
                var ev = { type: evName, target: proxy };
                var handler = proxy['on' + evName];
                if (typeof handler === 'function') { try { handler.call(proxy, ev); } catch(_){} }
                var list = nativeListeners[evName] || [];
                for (var i = 0; i < list.length; i++) { try { list[i].call(proxy, ev); } catch(_){} }
              };
              var proxy = {
                UNSENT: 0, OPENED: 1, HEADERS_RECEIVED: 2, LOADING: 3, DONE: 4,
                responseType: '', timeout: 0, withCredentials: false,
                onreadystatechange: null, onload: null, onerror: null, onloadend: null, onabort: null, ontimeout: null,
                get readyState(){ return useNative ? stateObj.readyState : xhr.readyState; },
                get status(){ return useNative ? stateObj.status : xhr.status; },
                get statusText(){ return useNative ? stateObj.statusText : xhr.statusText; },
                get responseText(){ return useNative ? stateObj.responseText : xhr.responseText; },
                get response(){ return useNative ? stateObj.response : xhr.response; },
                get responseURL(){ return useNative ? stateObj.responseURL : xhr.responseURL; },
                open: function(m, u, asyncFlag) {
                  reqMethod = String(m || 'GET').toUpperCase();
                  reqUrl = String(u || '');
                  useNative = asyncFlag !== false && reqUrl.indexOf('http') === 0 && reqUrl.indexOf('https://ext-' + EXT_ID + '.local/') !== 0;
                  if (useNative) {
                    stateObj.readyState = 1;
                    stateObj.responseURL = reqUrl;
                    emit('readystatechange');
                  } else {
                    xhr.open.apply(xhr, arguments);
                  }
                },
                setRequestHeader: function(k, v) {
                  if (useNative) reqHeaders[k] = v;
                  else xhr.setRequestHeader(k, v);
                },
                getResponseHeader: function(k) {
                  if (useNative) return stateObj.headers[String(k || '').toLowerCase()] || null;
                  return xhr.getResponseHeader(k);
                },
                getAllResponseHeaders: function() {
                  if (useNative) {
                    return Object.keys(stateObj.headers).map(function(k){ return k + ': ' + stateObj.headers[k]; }).join('\r\n');
                  }
                  return xhr.getAllResponseHeaders();
                },
                overrideMimeType: function(m) { if (!useNative) xhr.overrideMimeType(m); },
                abort: function() { if (!useNative) xhr.abort(); },
                addEventListener: function(t, fn) {
                  if (!nativeListeners[t]) nativeListeners[t] = [];
                  nativeListeners[t].push(fn);
                  xhr.addEventListener(t, fn);
                },
                removeEventListener: function(t, fn) {
                  if (nativeListeners[t]) nativeListeners[t] = nativeListeners[t].filter(function(x){ return x !== fn; });
                  xhr.removeEventListener(t, fn);
                },
                send: function(body) {
                  if (!useNative) {
                    xhr.responseType = proxy.responseType;
                    xhr.onreadystatechange = proxy.onreadystatechange;
                    xhr.onload = proxy.onload;
                    xhr.onerror = proxy.onerror;
                    xhr.onloadend = proxy.onloadend;
                    return xhr.send(body);
                  }
                  window.fetch(reqUrl, { method: reqMethod, headers: reqHeaders, body: body }).then(function(resp){
                    stateObj.status = resp.status;
                    stateObj.statusText = resp.statusText;
                    stateObj.responseURL = resp.url || reqUrl;
                    resp.headers.forEach(function(v, k){ stateObj.headers[k.toLowerCase()] = v; });
                    var rt = (proxy.responseType || '').toLowerCase();
                    if (rt === 'arraybuffer') return resp.arrayBuffer().then(function(buf){ return { val: buf, txt: '' }; });
                    if (rt === 'blob') return resp.blob().then(function(bl){ return { val: bl, txt: '' }; });
                    return resp.text().then(function(txt){
                      if (rt === 'json') {
                        try { return { val: JSON.parse(txt), txt: txt }; } catch(_){ return { val: null, txt: txt }; }
                      }
                      return { val: txt, txt: txt };
                    });
                  }).then(function(res){
                    stateObj.responseText = res.txt;
                    stateObj.response = res.val;
                    stateObj.readyState = 4;
                    emit('readystatechange');
                    emit('load');
                    emit('loadend');
                  }, function(){
                    stateObj.readyState = 4;
                    stateObj.status = 0;
                    emit('readystatechange');
                    emit('error');
                    emit('loadend');
                  });
                }
              };
              return proxy;
            };
            ProxyXhr.__isMetaExtXhrProxy = true;
            ProxyXhr.prototype = OrigXhr.prototype;
            window.XMLHttpRequest = ProxyXhr;
          }
        }

        function doStorageGet(keys, cb) {
          var r = {};
          try {
            var kArg = keys == null ? 'null' : JSON.stringify(typeof keys === 'string' ? [keys] : keys);
            var raw = B ? B.storageGet(kArg) : (G ? G.storageGet(EXT_ID, kArg) : '{}');
            r = JSON.parse(raw || '{}');
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(r); }, 0);
          return Promise.resolve(r);
        }

        function doStorageSet(obj, cb) {
          try {
            var payload = JSON.stringify(obj || {});
            if (B) B.storageSet(payload);
            else if (G) G.storageSet(EXT_ID, payload);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        function doStorageRemove(keys, cb) {
          try {
            var arr = JSON.stringify(Array.isArray(keys) ? keys : [keys]);
            if (B) B.storageRemove(arr);
            else if (G) G.storageRemove(EXT_ID, arr);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        var storageArea = {
          get: doStorageGet,
          set: doStorageSet,
          remove: doStorageRemove,
          clear: function(cb){
            try {
              if (B && B.storageClear) B.storageClear();
              else if (G && G.storageClear) G.storageClear(EXT_ID);
            } catch(e){}
            if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
            return Promise.resolve();
          }
        };

        var sessionArea = {
          get: function(keys, cb) {
            var r = {};
            try {
              var kArg = keys == null ? 'null' : JSON.stringify(typeof keys === 'string' ? [keys] : keys);
              var raw = (B && B.sessionStorageGet) ? B.sessionStorageGet(kArg) : ((G && G.sessionStorageGet) ? G.sessionStorageGet(EXT_ID, kArg) : '');
              if (raw) { r = JSON.parse(raw); }
            } catch(e){}
            if (typeof cb === 'function') setTimeout(function(){ cb(r); }, 0);
            return Promise.resolve(r);
          },
          set: function(obj, cb) {
            try {
              var payload = JSON.stringify(obj || {});
              if (B && B.sessionStorageSet) B.sessionStorageSet(payload);
              else if (G && G.sessionStorageSet) G.sessionStorageSet(EXT_ID, payload);
            } catch(e){}
            if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
            return Promise.resolve();
          },
          remove: function(keys, cb) {
            try {
              var arr = JSON.stringify(Array.isArray(keys) ? keys : [keys]);
              if (B && B.sessionStorageRemove) B.sessionStorageRemove(arr);
              else if (G && G.sessionStorageRemove) G.sessionStorageRemove(EXT_ID, arr);
            } catch(e){}
            if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
            return Promise.resolve();
          },
          clear: function(cb) {
            try {
              if (B && B.sessionStorageClear) B.sessionStorageClear();
              else if (G && G.sessionStorageClear) G.sessionStorageClear(EXT_ID);
            } catch(e){}
            if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
            return Promise.resolve();
          }
        };

        function sendMsgImpl(a, b, c) {
          var msg = a;
          var cb = typeof b === 'function' ? b : (typeof c === 'function' ? c : undefined);
          if (typeof a === 'string' && arguments.length >= 2 && typeof b !== 'function') {
            msg = b;
            cb = typeof c === 'function' ? c : undefined;
          }
          var reqId = 'm_${safeSuffix}_' + (seq++);
          return new Promise(function(resolve) {
            var done = false;
            var pollTimer = null;
            var finish = function(val) {
              if (done) return;
              done = true;
              if (pollTimer !== null) {
                clearInterval(pollTimer);
                pollTimer = null;
              }
              resolve(val);
              if (typeof cb === 'function') {
                try { cb(val); } catch(e){}
              }
            };
            pendingMsgs[reqId] = finish;
            if (G && typeof G.takeReply === 'function') {
              pollTimer = setInterval(function() {
                if (done) {
                  clearInterval(pollTimer);
                  pollTimer = null;
                  return;
                }
                try {
                  var rep = G.takeReply(reqId);
                  if (rep !== null && rep !== undefined) {
                    window.__userExtResolvePageMsg(EXT_ID, reqId, String(rep));
                  }
                } catch(e){}
              }, 35);
            }
            setTimeout(function(){
              if (pendingMsgs[reqId]) {
                delete pendingMsgs[reqId];
                finish(undefined);
              }
            }, 45000);

            var curUrl = String((typeof location !== 'undefined' && location.href) || '');
            var msgStr = JSON.stringify(msg === undefined ? {} : msg);
            if (G && typeof G.sendToBackground === 'function') {
              G.sendToBackground(EXT_ID, SLOT_IDX, reqId, msgStr, curUrl, MY_FRAME_ID);
            } else if (B && typeof B.sendToBackground === 'function') {
              B.sendToBackground(reqId, msgStr, curUrl, MY_FRAME_ID);
            } else {
              finish(undefined);
            }
          });
        }

        function noopEvent() {
          return { addListener: function(){}, removeListener: function(){}, hasListener: function(){ return false; } };
        }

        window.chrome = window.chrome || {};
        if (!window.chrome.runtime || !window.chrome.runtime.__isMetaExtShim) {
          window.chrome.runtime = {
            __isMetaExtShim: true,
            id: EXT_ID,
            lastError: null,
            getURL: function(p) { return 'https://ext-' + EXT_ID + '.local/' + String(p || '').replace(/^\/+/, ''); },
            getManifest: function() { return ${manifestObj.toString()}; },
            getPlatformInfo: function(cb) {
              var info = { os: 'android', arch: 'arm64', nacl_arch: 'arm64' };
              if (typeof cb === 'function') cb(info);
              return Promise.resolve(info);
            },
            getContexts: function(filter, cb) {
              if (typeof filter === 'function') { cb = filter; filter = {}; }
              var list = [];
              var types = (filter && filter.contextTypes) || null;
              if ((!types || types.indexOf('BACKGROUND') >= 0)) {
                list.push({ contextType: 'BACKGROUND', documentUrl: 'https://ext-' + EXT_ID + '.local/background.html' });
              }
              if ((!types || types.indexOf('OFFSCREEN_DOCUMENT') >= 0) && B && B.hasOffscreen && B.hasOffscreen()) {
                list.push({ contextType: 'OFFSCREEN_DOCUMENT', documentUrl: 'https://ext-' + EXT_ID + '.local/offscreen.html' });
              }
              if (typeof cb === 'function') cb(list);
              return Promise.resolve(list);
            },
            openOptionsPage: function(cb) { if (typeof cb === 'function') cb(); return Promise.resolve(); },
            onMessage: {
              addListener: function(fn){ if (typeof fn === 'function') listeners.push(fn); },
              removeListener: function(fn){ listeners = listeners.filter(function(x){ return x !== fn; }); }
            },
            onConnect: {
              addListener: function(fn){ if (typeof fn === 'function') portListeners.push(fn); },
              removeListener: function(fn){ portListeners = portListeners.filter(function(x){ return x !== fn; }); }
            },
            onInstalled: {
              addListener: function(fn) {
                if (typeof fn === 'function') {
                  installedListeners.push(fn);
                  if (${if (ctxType == "bg") "true" else "false"}) {
                    setTimeout(function(){
                      try {
                        doStorageGet(null, function(st){
                          var keys = st ? Object.keys(st) : [];
                          var hasOtherKeys = keys.some(function(k){ return k !== '__extInstalledVer'; });
                          if (!st || st.__extInstalledVer !== EXT_VER || !hasOtherKeys) {
                            Promise.resolve(fn({ reason: 'install' })).then(function(){
                              doStorageSet({ __extInstalledVer: EXT_VER });
                            }, function(){});
                          }
                        });
                      } catch(e){}
                    }, 15);
                  }
                }
              },
              removeListener: function(){}
            },
            onStartup: noopEvent(),
            connect: function(optsOrExtId, maybeOpts) {
              var opts = (typeof optsOrExtId === 'string') ? (maybeOpts || {}) : (optsOrExtId || {});
              var portName = opts.name || 'port';
              var portId = 'p_${safeSuffix}_' + (seq++);
              var pObj = makePortObj(portId, portName);
              var curUrl = String((typeof location !== 'undefined' && location.href) || '');
              if (G && G.openPort) G.openPort(EXT_ID, SLOT_IDX, portId, portName, curUrl, MY_FRAME_ID);
              else if (B && B.openPort) B.openPort(portId, portName, curUrl, MY_FRAME_ID);
              return pObj;
            },
            sendMessage: sendMsgImpl
          };
        }

        if (!window.chrome.storage || !window.chrome.storage.__isMetaExtShim) {
          window.chrome.storage = {
            __isMetaExtShim: true,
            local: storageArea,
            sync: storageArea,
            managed: storageArea,
            session: sessionArea,
            onChanged: {
              addListener: function(fn){ if (typeof fn === 'function') storageListeners.push(fn); },
              removeListener: function(fn){ storageListeners = storageListeners.filter(function(x){ return x !== fn; }); }
            }
          };
        }

        window.chrome.tabs = window.chrome.tabs || {
          query: function(q, cb){
            if (typeof q === 'function') { cb = q; q = {}; }
            var arr = [{ id: 1000 + (SLOT_IDX >= 0 ? SLOT_IDX : 0), windowId: 1, index: (SLOT_IDX >= 0 ? SLOT_IDX : 0), active: true, status: 'complete', url: location.href }];
            try {
              if (B && typeof B.queryTabs === 'function') {
                arr = JSON.parse(B.queryTabs(JSON.stringify(q || {})) || '[]');
              } else if (G && typeof G.queryTabs === 'function') {
                arr = JSON.parse(G.queryTabs(SLOT_IDX) || '[]');
              }
            } catch(e){}
            if (typeof cb === 'function') cb(arr);
            return Promise.resolve(arr);
          },
          get: function(tabId, cb){
            var arr = [];
            try {
              if (B && typeof B.queryTabs === 'function') arr = JSON.parse(B.queryTabs('{}') || '[]');
            } catch(_){}
            var found = arr.filter(function(t){ return t.id === Number(tabId); })[0];
            var t = found || { id: Number(tabId) || 1000, windowId: 1, active: true, url: location.href };
            if (typeof cb === 'function') cb(t);
            return Promise.resolve(t);
          },
          sendMessage: function(tabId, msg, optsOrCb, maybeCb){
            var sIdx = Number(tabId) >= 1000 ? (Number(tabId) - 1000) % 4 : 0;
            var opts = (optsOrCb && typeof optsOrCb === 'object') ? optsOrCb : {};
            var cb = typeof optsOrCb === 'function' ? optsOrCb : (typeof maybeCb === 'function' ? maybeCb : null);
            var fId = Number(opts.frameId) || 0;
            var reqId = 'tm_${safeSuffix}_' + (seq++);
            return new Promise(function(resolve){
              var finished = false;
              var done = function(val) {
                if (finished) return;
                finished = true;
                resolve(val);
                if (cb) { try { cb(val); } catch(_){} }
              };
              pendingTabMsgs[reqId] = done;
              setTimeout(function(){
                if (pendingTabMsgs[reqId]) {
                  delete pendingTabMsgs[reqId];
                  done(undefined);
                }
              }, 20000);
              if (B && typeof B.sendToTab === 'function') {
                B.sendToTab(sIdx, reqId, fId, JSON.stringify(msg === undefined ? {} : msg));
              } else {
                delete pendingTabMsgs[reqId];
                done(undefined);
              }
            });
          },
          connect: function(tabId, opts) {
            var sIdx = Number(tabId) >= 1000 ? (Number(tabId) - 1000) % 4 : 0;
            var portName = (opts && opts.name) || 'port';
            var fId = (opts && Number(opts.frameId)) || 0;
            var portId = 'tp_${safeSuffix}_' + (seq++);
            var pObj = makePortObj(portId, portName);
            var curUrl = String((typeof location !== 'undefined' && location.href) || '');
            if (B && B.openTabPort) B.openTabPort(portId, sIdx, fId, portName, curUrl);
            return pObj;
          },
          create: function(opts, cb){ var t = { id: 1000, url: (opts && opts.url) || 'about:blank', active: true }; if (cb) cb(t); return Promise.resolve(t); },
          update: function(id, opts, cb){
            if (typeof id === 'object') { opts = id; cb = opts; id = 1000; }
            var sIdx = Number(id) >= 1000 ? (Number(id) - 1000) % 4 : 0;
            if (B && B.updateTabUrl && opts && opts.url) B.updateTabUrl(sIdx, String(opts.url));
            var t = { id: id || 1000, url: (opts && opts.url) || location.href, active: true };
            if (cb) cb(t);
            return Promise.resolve(t);
          },
          remove: function(id, cb){ if (cb) cb(); return Promise.resolve(); },
          reload: function(id, opts, cb){
            if (typeof opts === 'function') { cb = opts; opts = {}; }
            var sIdx = Number(id) >= 1000 ? (Number(id) - 1000) % 4 : 0;
            if (B && B.reloadTab) B.reloadTab(sIdx);
            if (cb) cb();
            return Promise.resolve();
          },
          onUpdated: {
            addListener: function(fn){ if (typeof fn === 'function') tabUpdatedListeners.push(fn); },
            removeListener: function(fn){ tabUpdatedListeners = tabUpdatedListeners.filter(function(x){ return x !== fn; }); }
          },
          onRemoved: noopEvent(),
          onCreated: noopEvent(),
          onActivated: noopEvent()
        };

        window.chrome.offscreen = window.chrome.offscreen || {
          Reason: { DOM_PARSER: 'DOM_PARSER', DOM_SCRAPING: 'DOM_SCRAPING', AUDIO_PLAYBACK: 'AUDIO_PLAYBACK', BLOBS: 'BLOBS', WORKERS: 'WORKERS' },
          hasDocument: function(cb){
            var has = B && B.hasOffscreen ? Boolean(B.hasOffscreen()) : false;
            if (typeof cb === 'function') cb(has);
            return Promise.resolve(has);
          },
          createDocument: function(opts, cb){
            if (B && B.createOffscreen && opts && opts.url) B.createOffscreen(String(opts.url));
            return new Promise(function(resolve){
              var tries = 0;
              var check = function() {
                tries++;
                var ready = B && B.isOffscreenReady ? Boolean(B.isOffscreenReady()) : true;
                if (ready || tries >= 160) {
                  if (typeof cb === 'function') cb();
                  resolve();
                } else {
                  setTimeout(check, 25);
                }
              };
              setTimeout(check, 25);
            });
          },
          closeDocument: function(cb){
            if (B && B.closeOffscreen) B.closeOffscreen();
            if (typeof cb === 'function') cb();
            return Promise.resolve();
          }
        };

        var actionApi = {
          setBadgeText: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          setBadgeBackgroundColor: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          setBadgeTextColor: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          setIcon: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          setTitle: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          getBadgeText: function(o, cb){ if (cb) cb(''); return Promise.resolve(''); },
          enable: function(id, cb){ if (cb) cb(); return Promise.resolve(); },
          disable: function(id, cb){ if (cb) cb(); return Promise.resolve(); },
          onClicked: noopEvent()
        };
        window.chrome.action = window.chrome.action || actionApi;
        window.chrome.browserAction = window.chrome.browserAction || actionApi;

        window.chrome.alarms = window.chrome.alarms || {
          create: function(name, info){
            if (typeof name === 'object') { info = name; name = ''; }
            name = String(name || '');
            info = info || {};
            if (alarmTimers[name]) { clearTimeout(alarmTimers[name]); clearInterval(alarmTimers[name]); }
            var delayMs = 0;
            if (typeof info.when === 'number') delayMs = Math.max(0, info.when - Date.now());
            else if (typeof info.delayInMinutes === 'number') delayMs = Math.max(50, info.delayInMinutes * 60000);
            else if (typeof info.periodInMinutes === 'number') delayMs = Math.max(50, info.periodInMinutes * 60000);
            var periodMs = (typeof info.periodInMinutes === 'number') ? Math.max(50, info.periodInMinutes * 60000) : 0;
            var alarmObj = { name: name, scheduledTime: Date.now() + delayMs, periodInMinutes: info.periodInMinutes };
            activeAlarms[name] = alarmObj;
            var fire = function() {
              for (var i = 0; i < alarmListeners.length; i++) {
                try { alarmListeners[i](alarmObj); } catch(_){}
              }
            };
            alarmTimers[name] = setTimeout(function(){
              fire();
              if (periodMs > 0) {
                alarmTimers[name] = setInterval(fire, periodMs);
              } else {
                delete activeAlarms[name];
                delete alarmTimers[name];
              }
            }, delayMs);
          },
          get: function(n, cb){
            if (typeof n === 'function') { cb = n; n = ''; }
            var a = activeAlarms[String(n || '')] || null;
            if (cb) cb(a);
            return Promise.resolve(a);
          },
          getAll: function(cb){
            var list = Object.keys(activeAlarms).map(function(k){ return activeAlarms[k]; });
            if (cb) cb(list);
            return Promise.resolve(list);
          },
          clear: function(n, cb){
            if (typeof n === 'function') { cb = n; n = ''; }
            n = String(n || '');
            var existed = !!activeAlarms[n];
            if (alarmTimers[n]) { clearTimeout(alarmTimers[n]); clearInterval(alarmTimers[n]); }
            delete alarmTimers[n];
            delete activeAlarms[n];
            if (cb) cb(existed);
            return Promise.resolve(existed);
          },
          clearAll: function(cb){
            Object.keys(alarmTimers).forEach(function(k){ clearTimeout(alarmTimers[k]); clearInterval(alarmTimers[k]); });
            alarmTimers = {};
            activeAlarms = {};
            if (cb) cb(true);
            return Promise.resolve(true);
          },
          onAlarm: {
            addListener: function(fn){ if (typeof fn === 'function') alarmListeners.push(fn); },
            removeListener: function(fn){ alarmListeners = alarmListeners.filter(function(x){ return x !== fn; }); }
          }
        };

        window.chrome.scripting = window.chrome.scripting || {
          executeScript: function(o, cb){
            var reqId = 'sc_${safeSuffix}_' + (seq++);
            return new Promise(function(resolve){
              pendingScripts[reqId] = function(res) {
                resolve(res);
                if (cb) { try { cb(res); } catch(_){} }
              };
              setTimeout(function(){
                if (pendingScripts[reqId]) {
                  delete pendingScripts[reqId];
                  resolve([]);
                  if (cb) { try { cb([]); } catch(_){} }
                }
              }, 8000);
              if (B && B.executeScripting) {
                var target = (o && o.target) || {};
                var spec = {
                  tabId: target.tabId || 1000,
                  allFrames: Boolean(target.allFrames),
                  frameId: (target.frameIds && target.frameIds.length > 0) ? target.frameIds[0] : 0,
                  files: (o && o.files) || [],
                  func: (o && typeof o.func === 'function') ? o.func.toString() : '',
                  args: JSON.stringify((o && o.args) || [])
                };
                B.executeScripting(reqId, JSON.stringify(spec));
              } else {
                delete pendingScripts[reqId];
                resolve([]);
                if (cb) cb([]);
              }
            });
          },
          insertCSS: function(o, cb){
            if (B && B.executeScripting) {
              var target = (o && o.target) || {};
              var reqId = 'css_${safeSuffix}_' + (seq++);
              var spec = {
                tabId: target.tabId || 1000,
                allFrames: Boolean(target.allFrames),
                cssFiles: (o && o.files) || [],
                css: (o && o.css) || ''
              };
              B.executeScripting(reqId, JSON.stringify(spec));
            }
            if (cb) cb();
            return Promise.resolve();
          },
          registerContentScripts: function(scripts, cb){
            if (B && B.registerContentScripts) B.registerContentScripts(JSON.stringify(scripts || []));
            if (cb) cb();
            return Promise.resolve();
          },
          getRegisteredContentScripts: function(filter, cb){
            if (typeof filter === 'function') { cb = filter; }
            var list = [];
            try { if (B && B.getRegisteredContentScripts) list = JSON.parse(B.getRegisteredContentScripts() || '[]'); } catch(_){}
            if (cb) cb(list);
            return Promise.resolve(list);
          },
          unregisterContentScripts: function(filter, cb){
            if (typeof filter === 'function') { cb = filter; filter = {}; }
            if (B && B.unregisterContentScripts) B.unregisterContentScripts(JSON.stringify(filter || {}));
            if (cb) cb();
            return Promise.resolve();
          }
        };

        window.chrome.windows = window.chrome.windows || {
          getCurrent: function(cb){ var w = { id: 1, focused: true }; if (cb) cb(w); return Promise.resolve(w); },
          getLastFocused: function(cb){ var w = { id: 1, focused: true }; if (cb) cb(w); return Promise.resolve(w); },
          getAll: function(o, cb){ if (typeof o === 'function') cb = o; var a = [{ id: 1, focused: true }]; if (cb) cb(a); return Promise.resolve(a); },
          onFocusChanged: noopEvent()
        };

        window.chrome.permissions = window.chrome.permissions || {
          contains: function(p, cb){ if (cb) cb(true); return Promise.resolve(true); },
          request: function(p, cb){ if (cb) cb(true); return Promise.resolve(true); },
          getAll: function(cb){ var r = { origins: ['<all_urls>'], permissions: ['storage'] }; if (cb) cb(r); return Promise.resolve(r); },
          remove: function(p, cb){ if (cb) cb(true); return Promise.resolve(true); }
        };

        window.chrome.notifications = window.chrome.notifications || {
          create: function(a, b, cb){ if (typeof b === 'function') cb = b; if (cb) cb('n1'); return Promise.resolve('n1'); },
          clear: function(id, cb){ if (cb) cb(true); return Promise.resolve(true); },
          onClicked: noopEvent()
        };

        window.chrome.contextMenus = window.chrome.contextMenus || {
          create: function(){ return 'm1'; },
          update: function(id, p, cb){ if (cb) cb(); return Promise.resolve(); },
          remove: function(id, cb){ if (cb) cb(); return Promise.resolve(); },
          removeAll: function(cb){ if (cb) cb(); return Promise.resolve(); },
          onClicked: noopEvent()
        };

        window.chrome.webNavigation = window.chrome.webNavigation || {
          onBeforeNavigate: noopEvent(),
          onCommitted: noopEvent(),
          onCompleted: noopEvent(),
          onDOMContentLoaded: noopEvent(),
          getAllFrames: function(d, cb){ if (cb) cb([]); return Promise.resolve([]); }
        };

        window.chrome.webRequest = window.chrome.webRequest || {
          onBeforeRequest: {
            addListener: function(fn){ if (typeof fn === 'function') { webRequestBeforeListeners.push(fn); if (B && B.enableWebRequest) B.enableWebRequest(); } },
            removeListener: function(fn){ webRequestBeforeListeners = webRequestBeforeListeners.filter(function(x){ return x !== fn; }); }
          },
          onBeforeSendHeaders: noopEvent(),
          onHeadersReceived: {
            addListener: function(fn){ if (typeof fn === 'function') { webRequestHeadersListeners.push(fn); if (B && B.enableWebRequest) B.enableWebRequest(); } },
            removeListener: function(fn){ webRequestHeadersListeners = webRequestHeadersListeners.filter(function(x){ return x !== fn; }); }
          },
          onCompleted: {
            addListener: function(fn){ if (typeof fn === 'function') { webRequestCompletedListeners.push(fn); if (B && B.enableWebRequest) B.enableWebRequest(); } },
            removeListener: function(fn){ webRequestCompletedListeners = webRequestCompletedListeners.filter(function(x){ return x !== fn; }); }
          }
        };

        window.chrome.declarativeNetRequest = window.chrome.declarativeNetRequest || {
          updateDynamicRules: function(o, cb){
            if (B && B.updateDnrRules) B.updateDnrRules(JSON.stringify(o || {}), false);
            if (cb) cb();
            return Promise.resolve();
          },
          getDynamicRules: function(cb){
            var arr = [];
            try { if (B && B.getDnrRules) arr = JSON.parse(B.getDnrRules(false) || '[]'); } catch(_){}
            if (cb) cb(arr);
            return Promise.resolve(arr);
          },
          updateSessionRules: function(o, cb){
            if (B && B.updateDnrRules) B.updateDnrRules(JSON.stringify(o || {}), true);
            if (cb) cb();
            return Promise.resolve();
          },
          getSessionRules: function(cb){
            var arr = [];
            try { if (B && B.getDnrRules) arr = JSON.parse(B.getDnrRules(true) || '[]'); } catch(_){}
            if (cb) cb(arr);
            return Promise.resolve(arr);
          }
        };

        window.chrome.i18n = window.chrome.i18n || { getMessage: function(k){ return k; } };
        if (typeof window.browser === 'undefined') {
          window.browser = window.chrome;
        }
      })();
    """.trimIndent()
  }
}
