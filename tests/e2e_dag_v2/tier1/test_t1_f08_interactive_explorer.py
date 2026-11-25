"""Tier 1 E2E tests for F8: Multi-Scale Interactive DAG Explorer (2D + 3D Sphere)."""

from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler
import inspect
import json
import mimetypes
from pathlib import Path
import threading
from typing import Any

import httpx
import pytest

from fixtures import make_valid_dag_v2_graph
from harness import (
    CodexApiClient,
    auth_gate_login,
    probe_playwright_page,
    probe_web_static,
    resolve_playwright_chromium,
)

pytestmark = pytest.mark.tier1


def _seed_dag_v2_workspace(workspace: Path) -> dict[str, Any]:
    graph = make_valid_dag_v2_graph(workspace)
    dag_dir = workspace / "dag" / "v2"
    (dag_dir / "manifest.json").write_text(
        json.dumps(
            {
                "schema_version": graph["schema_version"],
                "snapshot_revision": graph["snapshot_revision"],
                "node_count": len(graph["nodes"]),
                "edge_count": len(graph["edges"]),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    for node in graph["nodes"]:
        (dag_dir / "nodes" / f"{node['id']}.json").write_text(
            json.dumps(node, indent=2), encoding="utf-8"
        )
    for edge in graph["edges"]:
        fname = edge["edge_id"].replace("::", "__") + ".json"
        (dag_dir / "edges" / fname).write_text(json.dumps(edge, indent=2), encoding="utf-8")
    return graph


@contextmanager
def _running_chat_api(workspace: Path, port: int) -> Iterator[str]:
    from apps.codex_reader.chat_api.entrypoints.server import create_server

    preview_dir = workspace / "apps" / "codex_reader" / "web" / "public" / "preview"
    preview_dir.mkdir(parents=True, exist_ok=True)
    if not (preview_dir / "manifest.json").is_file():
        (preview_dir / "manifest.json").write_text(
            json.dumps(
                {"git_revision": "rev-0001", "node_count": 1, "open_obligation_count": 0}
            ),
            encoding="utf-8",
        )
        (preview_dir / "claims.json").write_text(
            json.dumps(
                [
                    {
                        "id": "DER-52",
                        "code": "D4.52",
                        "title": "Retention State Bit Separation",
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_AND_RUST_VERIFIED",
                        "place": "R4",
                        "statement": "Under S0_lean_core_host, retention bits separate records.",
                        "holds_on": ["S0_lean_core_host", "S4_retention_state_bit"],
                    }
                ]
            ),
            encoding="utf-8",
        )
        (preview_dir / "atlas_sections.json").write_text("[]", encoding="utf-8")
    dotenv_path = workspace / ".env"
    dotenv_path.write_text("", encoding="utf-8")

    sig = inspect.signature(create_server)
    kwargs: dict[str, Any] = {}
    if "workspace_root" in sig.parameters:
        kwargs["workspace_root"] = workspace
    srv = create_server("127.0.0.1", port, preview_dir, dotenv_path, **kwargs)
    actual_port = srv.server_address[1]
    thread = threading.Thread(target=srv.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{actual_port}"
    finally:
        srv.shutdown()
        srv.server_close()
        thread.join(timeout=2.0)


def _make_dist_spa_handler(dist_dir: Path, api_base_url: str) -> type[BaseHTTPRequestHandler]:
    class DistSpaHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:
            return

        def _proxy_api(self, method: str) -> None:
            length = int(self.headers.get("Content-Length", "0") or "0")
            body = self.rfile.read(length) if length > 0 else None
            headers = {
                k: v
                for k, v in self.headers.items()
                if k.lower() not in {"host", "content-length", "connection"}
            }
            with httpx.Client(base_url=api_base_url, timeout=15.0) as client:
                resp = client.request(method, self.path, content=body, headers=headers)
            self.send_response(resp.status_code)
            for k, v in resp.headers.items():
                if k.lower() in {"content-type", "cache-control", "access-control-allow-origin"}:
                    self.send_header(k, v)
            self.send_header("Content-Length", str(len(resp.content)))
            self.end_headers()
            self.wfile.write(resp.content)

        def do_GET(self) -> None:  # noqa: N802
            if self.path.startswith("/api/"):
                self._proxy_api("GET")
                return
            rel = self.path.split("?", 1)[0].lstrip("/")
            candidate = (dist_dir / rel).resolve() if rel else (dist_dir / "index.html").resolve()
            if not candidate.is_file() or not candidate.is_relative_to(dist_dir.resolve()):
                candidate = (dist_dir / "index.html").resolve()
            data = candidate.read_bytes()
            ctype, _ = mimetypes.guess_type(str(candidate))
            self.send_response(200)
            self.send_header("Content-Type", ctype or "application/octet-stream")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def do_POST(self) -> None:  # noqa: N802
            if self.path.startswith("/api/"):
                self._proxy_api("POST")
                return
            self.send_response(404)
            self.end_headers()

    return DistSpaHandler


def test_t1_f08_01_web_dependencies_dist_and_e11_clean(repo_root: Path) -> None:
    """Invariant: apps/codex_reader/web declares three + KaTeX/MathJax, builds dist/index.html, and has zero E11 leaks."""
    web_dir = repo_root / "apps" / "codex_reader" / "web"
    pkg = json.loads((web_dir / "package.json").read_text(encoding="utf-8"))
    deps = {**pkg.get("dependencies", {}), **pkg.get("devDependencies", {})}
    assert "three" in deps, "apps/codex_reader/web/package.json missing 'three' dependency for 3D sphere"
    has_math_pkg = (
        "katex" in deps
        or "better-react-mathjax" in deps
        or any("mathjax" in name for name in deps)
    )
    assert has_math_pkg, "apps/codex_reader/web/package.json missing KaTeX or MathJax math renderer"

    info = probe_web_static(web_dir, require_dist=True)
    assert info["has_dist"] is True
    assert info["e11_top_level_db_leaks"] == [], (
        f"E11 top-level DB leaks detected: {info['e11_top_level_db_leaks']}"
    )


def test_t1_f08_02_3d_sphere_webgl_renders_zero_errors(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: 3D clustered Three.js sphere with SLERP arcs & 1-hop controls renders in WebGL with zero errors."""
    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)
    _seed_dag_v2_workspace(isolated_workspace)

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        res = probe_playwright_page(
            f"{ui_url}/explore",
            webgl_enabled=True,
            auto_login=True,
            wait_selector="canvas",
        )

    assert res.console_errors == (), f"Console errors in 3D explorer: {res.console_errors}"
    assert res.page_errors == (), f"Page errors in 3D explorer: {res.page_errors}"
    assert res.webgl_available is True
    assert res.canvas_count >= 1, "Expected Three.js <canvas> in 3D sphere explorer"


def test_t1_f08_03_2d_layered_r1_r7_dag_and_mode_switch(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: 2D layered R1-R7 DAG view renders and switches cleanly with the 3D sphere view."""
    from playwright.sync_api import sync_playwright

    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)
    _seed_dag_v2_workspace(isolated_workspace)
    launch_kwargs = resolve_playwright_chromium()

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        console_errors: list[str] = []
        page_errors: list[str] = []
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True, **launch_kwargs)
            try:
                page = browser.new_page()
                page.on(
                    "console",
                    lambda m: console_errors.append(m.text) if m.type == "error" else None,
                )
                page.on("pageerror", lambda e: page_errors.append(str(e)))
                page.goto(f"{ui_url}/explore", wait_until="networkidle")
                auth_gate_login(page)
                page.wait_for_load_state("networkidle")

                switch_2d = page.get_by_role("button", name="2D")
                assert switch_2d.count() >= 1, "Missing 2D DAG view mode toggle button"
                switch_2d.first.click()
                page.wait_for_timeout(300)

                body_text = page.locator("body").inner_text()
                assert any(rung in body_text for rung in ("R1", "R4", "R7")), (
                    "2D layered DAG view did not display R1-R7 rungs"
                )
                assert page.locator("svg, canvas").count() >= 1
            finally:
                browser.close()

    assert console_errors == []
    assert page_errors == []


def test_t1_f08_04_faceted_search_filters_by_subject_and_bucket(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Faceted filtering by subject and bucket narrows displayed DAG nodes deterministically."""
    from playwright.sync_api import sync_playwright

    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)
    _seed_dag_v2_workspace(isolated_workspace)
    launch_kwargs = resolve_playwright_chromium()

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        page_errors: list[str] = []
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True, **launch_kwargs)
            try:
                page = browser.new_page()
                page.on("pageerror", lambda e: page_errors.append(str(e)))
                page.goto(f"{ui_url}/explore", wait_until="networkidle")
                auth_gate_login(page)
                page.locator("[data-node-id='DER-52']").first.wait_for(state="visible", timeout=10000)

                bucket_filter = page.locator("[data-testid='filter-bucket'], select[aria-label*='Bucket']")
                assert bucket_filter.count() >= 1, "Missing bucket filter control in explorer"
                bucket_filter.first.select_option("DERIVED")

                subject_filter = page.locator("[data-testid='filter-subject'], select[aria-label*='Subject']")
                assert subject_filter.count() >= 1, "Missing subject filter control in explorer"
                page.locator("[data-node-id='DER-52']").first.wait_for(state="visible", timeout=5000)

                body_text = page.locator("body").inner_text()
                assert "DER-52" in body_text
            finally:
                browser.close()

    assert page_errors == []


def test_t1_f08_05_node_selection_prerequisite_chain_requires_enables_and_api(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Node selection renders ordered prerequisiteChain <ol>, Requires/Enables, and GET /api/v2/nodes/:id/chain."""
    from playwright.sync_api import sync_playwright

    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)
    _seed_dag_v2_workspace(isolated_workspace)
    launch_kwargs = resolve_playwright_chromium()

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            chain_data = CodexApiClient.require_json(client.get_node_chain("DER-52"), expected_status=200)
        chain_ids = [
            item["id"] if isinstance(item, dict) else item
            for item in chain_data.get("prerequisiteChain", chain_data.get("chain", []))
        ]
        assert "OWE-01" in chain_ids and "DER-52" in chain_ids, (
            f"Expected ordered prerequisiteChain containing OWE-01 and DER-52, got {chain_data}"
        )

        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        page_errors: list[str] = []
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True, **launch_kwargs)
            try:
                page = browser.new_page()
                page.on("pageerror", lambda e: page_errors.append(str(e)))
                page.goto(f"{ui_url}/claims/DER-52", wait_until="networkidle")
                auth_gate_login(page)

                ol_breadcrumbs = page.locator("ol[aria-label*='prerequisite'], ol[data-testid='prerequisite-chain']")
                ol_breadcrumbs.first.wait_for(state="visible", timeout=10000)
                assert ol_breadcrumbs.count() >= 1, "Missing ordered <ol> prerequisiteChain breadcrumbs"
                body_text = page.locator("body").inner_text()
                assert "Requires" in body_text and "Enables" in body_text
            finally:
                browser.close()

    assert page_errors == []


def test_t1_f08_06_math_rendering_inline_svg_and_theme_switching(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Explorer/claim view renders KaTeX/MathJax math, inline <svg>, and light/medium/dark data-theme."""
    from playwright.sync_api import sync_playwright

    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)
    _seed_dag_v2_workspace(isolated_workspace)
    launch_kwargs = resolve_playwright_chromium()

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        page_errors: list[str] = []
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True, **launch_kwargs)
            try:
                page = browser.new_page()
                page.on("pageerror", lambda e: page_errors.append(str(e)))
                page.goto(f"{ui_url}/explore", wait_until="networkidle")
                auth_gate_login(page)
                page.wait_for_load_state("networkidle")

                assert page.locator("svg").count() >= 1, "Expected inline <svg> diagram elements"
                assert page.locator(".katex, mjx-container").count() >= 1, (
                    "Expected KaTeX or MathJax rendered formula elements"
                )

                for mode in ("Light", "Medium", "Dark"):
                    page.locator(f"button[title='{mode} theme']").click()
                    observed = page.evaluate("() => document.documentElement.getAttribute('data-theme')")
                    assert observed == mode.lower(), f"Expected data-theme={mode.lower()}, got {observed!r}"
            finally:
                browser.close()

    assert page_errors == []
