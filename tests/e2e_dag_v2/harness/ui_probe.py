"""Static, HTTP/SPA, and headless Playwright UI probe for Omega Codex Reader (E8, E11)."""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
from typing import Any, Sequence

from bs4 import BeautifulSoup
import httpx


@dataclass(frozen=True, slots=True)
class UiProbeResult:
    """Observed browser render state from Playwright."""

    url: str
    title: str
    root_html: str
    text_content: str
    console_errors: tuple[str, ...]
    page_errors: tuple[str, ...]
    canvas_count: int
    svg_count: int
    webgl_available: bool
    reduced_motion: bool


def resolve_playwright_chromium() -> dict[str, str]:
    """Resolve an available Chromium/Edge/Chrome launch target for Playwright 1.56.0.

    Playwright 1.56.0's default `chromium-1194` path is absent on this workstation,
    so we resolve explicitly in deterministic priority order and fail closed if none exist.
    """
    override = os.environ.get("PLAYWRIGHT_CHROMIUM_EXECUTABLE")
    if override is not None:
        if not override.strip() or not Path(override).is_file():
            raise FileNotFoundError(
                f"PLAYWRIGHT_CHROMIUM_EXECUTABLE is set to {override!r}, which does not exist on disk."
            )
        return {"executable_path": override}

    local_app_data = Path(os.environ.get("LOCALAPPDATA", "")) / "ms-playwright"
    if local_app_data.is_dir():
        shells = sorted(
            local_app_data.glob("chromium_headless_shell-*/chrome-headless-shell-win64/chrome-headless-shell.exe"),
            reverse=True,
        )
        if shells:
            return {"executable_path": str(shells[0])}
        chromes = sorted(
            local_app_data.glob("chromium-*/chrome-win64/chrome.exe"),
            reverse=True,
        )
        if chromes:
            return {"executable_path": str(chromes[0])}

    edge_exe = Path(r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe")
    if edge_exe.is_file():
        return {"channel": "msedge"}

    chrome_exe = Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe")
    if chrome_exe.is_file():
        return {"channel": "chrome"}

    raise AssertionError(
        "No Playwright Chromium/Edge/Chrome executable found. "
        "Set PLAYWRIGHT_CHROMIUM_EXECUTABLE or install ms-playwright chromium."
    )


def probe_web_static(
    web_dir: Path,
    *,
    require_dist: bool = False,
    require_node_modules: bool = False,
) -> dict[str, Any]:
    """Inspect static web config, index.html, routes, and E11 build-time DB-env safety."""
    if not web_dir.is_dir():
        raise AssertionError(f"Web directory missing: {web_dir}")

    index_html = web_dir / "index.html"
    pkg_json = web_dir / "package.json"
    vite_cfg = web_dir / "vite.config.ts"
    if not index_html.is_file():
        raise AssertionError(f"Missing web index.html: {index_html}")
    if not pkg_json.is_file():
        raise AssertionError(f"Missing web package.json: {pkg_json}")

    if require_node_modules and not (web_dir / "node_modules").is_dir():
        raise AssertionError(f"apps/codex_reader/web/node_modules missing at {web_dir / 'node_modules'}")
    if require_dist and not (web_dir / "dist" / "index.html").is_file():
        raise AssertionError(f"Built web bundle dist/index.html missing at {web_dir / 'dist'}")

    soup = BeautifulSoup(index_html.read_text(encoding="utf-8"), "html.parser")
    root_el = soup.find(id="root")
    if root_el is None:
        raise AssertionError(f"index.html missing <div id='root'>: {index_html}")

    pkg = json.loads(pkg_json.read_text(encoding="utf-8"))
    src_dir = web_dir / "src"
    top_level_db_leaks: list[str] = []
    if src_dir.is_dir():
        for ts_file in src_dir.rglob("*.ts*"):
            txt = ts_file.read_text(encoding="utf-8", errors="replace")
            if "neon(" in txt or "process.env.DATABASE_URL" in txt:
                top_level_db_leaks.append(str(ts_file.relative_to(web_dir)))

    return {
        "title": soup.title.get_text(strip=True) if soup.title else "",
        "has_root": True,
        "has_vite_config": vite_cfg.is_file(),
        "has_dist": (web_dir / "dist" / "index.html").is_file(),
        "has_node_modules": (web_dir / "node_modules").is_dir(),
        "scripts": pkg.get("scripts", {}),
        "e11_top_level_db_leaks": top_level_db_leaks,
    }


def probe_spa_http(
    base_url: str,
    routes: Sequence[str] = ("/",),
    *,
    timeout_s: float = 10.0,
) -> dict[str, dict[str, Any]]:
    """Probe SPA HTTP routes via httpx + BeautifulSoup."""
    results: dict[str, dict[str, Any]] = {}
    with httpx.Client(base_url=base_url.rstrip("/"), timeout=timeout_s) as client:
        for route in routes:
            resp = client.get(route)
            if resp.status_code != 200:
                raise AssertionError(f"SPA route {route!r} returned HTTP {resp.status_code}")
            soup = BeautifulSoup(resp.text, "html.parser")
            results[route] = {
                "status": resp.status_code,
                "title": soup.title.get_text(strip=True) if soup.title else "",
                "has_root": soup.find(id="root") is not None,
            }
    return results


def auth_gate_login(page: Any, *, timeout_ms: int = 5000) -> bool:
    """Submit local_preview AuthGate form if present; returns True if login form was submitted."""
    email_input = page.locator("#auth-email")
    if email_input.count() == 0:
        return False
    submit_btn = page.locator("form button[type='submit']")
    submit_btn.wait_for(state="visible", timeout=timeout_ms)
    submit_btn.click()
    email_input.wait_for(state="hidden", timeout=timeout_ms)
    return True


def probe_playwright_page(
    url: str,
    *,
    webgl_enabled: bool = True,
    reduced_motion: bool = False,
    auto_login: bool = False,
    wait_selector: str | None = None,
    timeout_ms: int = 10000,
) -> UiProbeResult:
    """Render a URL in headless Playwright Chromium with E8 WebGL & reduced-motion controls."""
    from playwright.sync_api import sync_playwright

    launch_kwargs = resolve_playwright_chromium()
    console_errors: list[str] = []
    page_errors: list[str] = []

    with sync_playwright() as pw:
        browser = pw.chromium.launch(headless=True, **launch_kwargs)
        try:
            context = browser.new_context(
                reduced_motion="reduce" if reduced_motion else "no-preference"
            )
            page = context.new_page()
            page.on(
                "console",
                lambda msg: console_errors.append(msg.text) if msg.type == "error" else None,
            )
            page.on("pageerror", lambda exc: page_errors.append(str(exc)))

            if not webgl_enabled:
                page.add_init_script(
                    """
                    (() => {
                      const origGetContext = HTMLCanvasElement.prototype.getContext;
                      HTMLCanvasElement.prototype.getContext = function(type, ...args) {
                        if (type === 'webgl' || type === 'webgl2' || type === 'experimental-webgl') {
                          return null;
                        }
                        return origGetContext.call(this, type, ...args);
                      };
                    })();
                    """
                )

            page.goto(url, wait_until="networkidle", timeout=timeout_ms)
            if auto_login:
                auth_gate_login(page, timeout_ms=timeout_ms)
                page.wait_for_load_state("networkidle", timeout=timeout_ms)

            if wait_selector:
                page.locator(wait_selector).first.wait_for(state="visible", timeout=timeout_ms)

            webgl_available = bool(
                page.evaluate(
                    """
                    () => {
                      const c = document.createElement('canvas');
                      return !!(c.getContext('webgl2') || c.getContext('webgl'));
                    }
                    """
                )
            )
            is_reduced = bool(
                page.evaluate("() => window.matchMedia('(prefers-reduced-motion: reduce)').matches")
            )
            title = page.title()
            root_loc = page.locator("#root")
            root_html = root_loc.inner_html() if root_loc.count() > 0 else page.content()
            text_content = page.locator("body").inner_text()
            canvas_count = page.locator("canvas").count()
            svg_count = page.locator("svg").count()
        finally:
            browser.close()

    return UiProbeResult(
        url=url,
        title=title,
        root_html=root_html,
        text_content=text_content,
        console_errors=tuple(console_errors),
        page_errors=tuple(page_errors),
        canvas_count=canvas_count,
        svg_count=svg_count,
        webgl_available=webgl_available,
        reduced_motion=is_reduced,
    )
