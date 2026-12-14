/*
 * Anomalon design system v1 — behaviour.
 * Load:  <script src="https://anomalon.com/ds/v1/anomalon.js" defer></script>
 *
 *  - <div data-an-header data-tool="Simplex-NF" data-nav="Synthesis=/,Quickstart=/#quickstart"></div>
 *      renders the shared header. data-tool and data-nav are optional;
 *      "All tools" is always appended unless data-no-all is present.
 *  - <div data-an-footer data-tool="Simplex-NF Studio" data-source="https://github.com/..."></div>
 *      renders the shared footer.
 *  - <button data-an-copy="#id-of-pre">Copy</button> copies the target's text.
 *  - <button data-an-theme>…</button> switches light/dark. Light stays the default;
 *      the visitor's choice is kept in localStorage("an-theme") and set as
 *      data-theme on <html>. The shared header renders this button.
 * No dependencies. Safe to load twice.
 */
(function () {
  "use strict";
  if (window.Anomalon) return;
  var HOME = "https://anomalon.com";
  var MARK =
    '<svg viewBox="0 0 22 22" aria-hidden="true"><rect x="1" y="1" width="20" height="20" rx="4" fill="none" stroke="currentColor" stroke-width="1.6"/>' +
    '<path d="M6 15.5 11 6l5 9.5" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linejoin="round"/>' +
    '<circle cx="11" cy="12.6" r="1.7" fill="var(--an-accent)"/></svg>';

  var SUN = '<svg class="an-theme__sun" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="4.2" fill="none" stroke="currentColor" stroke-width="1.6"/><path d="M12 2.5v2.2M12 19.3v2.2M2.5 12h2.2M19.3 12h2.2M5.3 5.3l1.6 1.6M17.1 17.1l1.6 1.6M5.3 18.7l1.6-1.6M17.1 6.9l1.6-1.6" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/></svg>';
  var MOON = '<svg class="an-theme__moon" viewBox="0 0 24 24" aria-hidden="true"><path d="M19.5 14.6A7.8 7.8 0 0 1 9.4 4.5a7.8 7.8 0 1 0 10.1 10.1Z" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linejoin="round"/></svg>';
  var THEME_BTN = '<button type="button" class="an-btn an-btn--ghost an-theme" data-an-theme aria-label="Dark theme" aria-pressed="false">' + MOON + SUN + "</button>";

  function storedTheme() { try { var t = localStorage.getItem("an-theme"); return t === "dark" || t === "light" ? t : null; } catch (e) { return null; } }
  function syncThemeButtons() {
    var dark = document.documentElement.getAttribute("data-theme") === "dark";
    document.querySelectorAll("[data-an-theme]").forEach(function (b) { b.setAttribute("aria-pressed", String(dark)); });
  }
  function setTheme(t) {
    document.documentElement.setAttribute("data-theme", t);
    try { localStorage.setItem("an-theme", t); } catch (e) {}
    syncThemeButtons();
  }
  (function () { var t = storedTheme(); if (t) document.documentElement.setAttribute("data-theme", t); })();

  function esc(s) { return String(s).replace(/[&<>"']/g, function (c) { return { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]; }); }

  function parseNav(spec) {
    if (!spec) return [];
    return spec.split(",").map(function (pair) {
      var i = pair.indexOf("=");
      return i < 0 ? null : { label: pair.slice(0, i).trim(), href: pair.slice(i + 1).trim() };
    }).filter(Boolean);
  }

  function isCurrent(href) {
    try {
      var u = new URL(href, location.href);
      if (u.origin !== location.origin) return false;
      var a = u.pathname.replace(/\/index\.html$/, "/").replace(/\.html$/, "");
      var b = location.pathname.replace(/\/index\.html$/, "/").replace(/\.html$/, "");
      return a === b && (!u.hash || u.hash === location.hash);
    } catch (e) { return false; }
  }

  function header(el) {
    var tool = el.getAttribute("data-tool");
    var home = el.getAttribute("data-home") || HOME + "/";
    var items = parseNav(el.getAttribute("data-nav"));
    if (!el.hasAttribute("data-no-all")) items.push({ label: tool ? "All tools" : "Tools", href: HOME + "/" });
    var nav = items.map(function (it) {
      return '<a href="' + esc(it.href) + '"' + (isCurrent(it.href) ? ' aria-current="page"' : "") + ">" + esc(it.label) + "</a>";
    }).join("");
    var id = "an-nav-" + Math.random().toString(36).slice(2, 8);
    el.outerHTML =
      '<header class="an-header"><div class="an-header__in">' +
      '<a class="an-brand" href="' + esc(home) + '">' + MARK + "Anomalon" + (tool ? ' <span class="an-brand__tool">/ ' + esc(tool) + "</span>" : "") + "</a>" +
      (nav ? '<button class="an-btn an-btn--ghost an-nav__toggle" aria-expanded="false" aria-controls="' + id + '">Menu</button>' +
        '<nav class="an-nav" id="' + id + '" aria-label="Main">' + nav + "</nav>" : "") +
      (el.hasAttribute("data-no-theme") ? "" : THEME_BTN) +
      "</div></header>";
  }

  function footer(el) {
    var tool = el.getAttribute("data-tool");
    var src = el.getAttribute("data-source");
    var year = new Date().getFullYear();
    el.outerHTML =
      '<footer class="an-footer"><div class="an-footer__in">' +
      "<span>" + (tool ? "Anomalon · " + esc(tool) : "© " + year + " Anomalon") + "</span>" +
      (src ? '<a href="' + esc(src) + '">Source</a>' : "") +
      '<a href="' + HOME + '/about/">About</a><a href="' + HOME + '/contact/">Contact</a>' +
      "</div></footer>";
  }

  function copyText(text, btn) {
    var done = function () { var t = btn.textContent; btn.textContent = "Copied"; setTimeout(function () { btn.textContent = t; }, 1400); };
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(text).then(done, function () { fallback(text); done(); });
    } else { fallback(text); done(); }
  }
  function fallback(text) {
    var ta = document.createElement("textarea"); ta.value = text; ta.setAttribute("readonly", "");
    ta.style.position = "fixed"; ta.style.opacity = "0"; document.body.appendChild(ta); ta.select();
    try { document.execCommand("copy"); } catch (e) {} document.body.removeChild(ta);
  }

  function init(root) {
    root = root || document;
    root.querySelectorAll("[data-an-header]").forEach(header);
    root.querySelectorAll("[data-an-footer]").forEach(footer);
    syncThemeButtons();
  }

  document.addEventListener("click", function (ev) {
    var th = ev.target.closest && ev.target.closest("[data-an-theme]");
    if (th) { setTheme(document.documentElement.getAttribute("data-theme") === "dark" ? "light" : "dark"); return; }
    var t = ev.target.closest && ev.target.closest(".an-nav__toggle");
    if (t) {
      var nav = document.getElementById(t.getAttribute("aria-controls"));
      var open = t.getAttribute("aria-expanded") !== "true";
      t.setAttribute("aria-expanded", String(open)); if (nav) nav.setAttribute("data-open", String(open));
      return;
    }
    var c = ev.target.closest && ev.target.closest("[data-an-copy]");
    if (c) {
      var sel = c.getAttribute("data-an-copy");
      var src = sel ? document.querySelector(sel) : c.parentElement.querySelector("pre, code");
      if (src) copyText(src.innerText, c);
    }
  });

  /* Left-hand nav: mark the section currently in view (aria-current="true"). */
  function lhnav() {
    /* phones: start with the Contents panel closed */
    var panel = document.querySelector("details.an-lhnav");
    if (panel && window.matchMedia && window.matchMedia("(max-width: 860px)").matches) panel.open = false;
    var links = Array.prototype.slice.call(document.querySelectorAll(".an-lhnav a[href^='#']"));
    if (!links.length || !("IntersectionObserver" in window)) return;
    var byId = {};
    links.forEach(function (a) { byId[decodeURIComponent(a.getAttribute("href").slice(1))] = a; });
    var visible = {};
    var io = new IntersectionObserver(function (entries) {
      entries.forEach(function (e) { visible[e.target.id] = e.isIntersecting ? e.boundingClientRect.top : undefined; });
      var best = null, top = Infinity;
      Object.keys(visible).forEach(function (id) { if (visible[id] !== undefined && visible[id] < top) { top = visible[id]; best = id; } });
      if (!best) return;
      links.forEach(function (a) { a.removeAttribute("aria-current"); });
      if (byId[best]) {
        byId[best].setAttribute("aria-current", "true");
        /* reveal the current item inside collapsed nested contents */
        for (var d = byId[best].parentElement; d && !d.classList.contains("an-lhnav"); d = d.parentElement)
          if (d.tagName === "DETAILS") d.open = true;
      }
    }, { rootMargin: "-64px 0px -60% 0px" });
    Object.keys(byId).forEach(function (id) { var el = document.getElementById(id); if (el) io.observe(el); });
  }

  window.Anomalon = { init: init, version: "1.4.0" };
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", lhnav); else lhnav();
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", function () { init(); });
  else init();
})();
