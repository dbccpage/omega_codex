"""Tier 2 boundary & adversarial E2E tests for F8 (E4, E8, large graph, AbortController, 404)."""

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
    compute_sha256_text,
    probe_playwright_page,
    probe_web_static,
    resolve_playwright_chromium,
)
from harness.contracts import DAG_V2_SCHEMA_VERSION

pytestmark = pytest.mark.tier2


def _seed_dag_v2_workspace(workspace: Path, graph: dict[str, Any] | None = None) -> dict[str, Any]:
    data = graph if graph is not None else make_valid_dag_v2_graph(workspace)
    dag_dir = workspace / "dag" / "v2"
    (dag_dir / "manifest.json").write_text(
        json.dumps(
            {
                "schema_version": data["schema_version"],
                "snapshot_revision": data["snapshot_revision"],
                "node_count": len(data["nodes"]),
                "edge_count": len(data["edges"]),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    for node in data["nodes"]:
        (dag_dir / "nodes" / f"{node['id']}.json").write_text(
            json.dumps(node, indent=2), encoding="utf-8"
        )
    for edge in data["edges"]:
        fname = edge["edge_id"].replace("::", "__") + ".json"
        (dag_dir / "edges" / fname).write_text(json.dumps(edge, indent=2), encoding="utf-8")
    return data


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
        (preview_dir / "claims.json").write_text("[]", encoding="utf-8")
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


def test_t2_f08_01_webgl_unavailable_falls_back_to_2d_dag_e8(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant (E8): When WebGL is unavailable, explorer degrades cleanly to 2D Canvas/SVG DAG view."""
    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)
    _seed_dag_v2_workspace(isolated_workspace)

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        res = probe_playwright_page(
            f"{ui_url}/explore",
            webgl_enabled=False,
            auto_login=True,
        )

    assert res.webgl_available is False
    assert res.page_errors == (), f"Uncaught errors on WebGL fallback: {res.page_errors}"
    assert res.svg_count >= 1 or res.canvas_count >= 1, (
        "Expected 2D SVG or 2D Canvas DAG fallback when WebGL is disabled"
    )
    assert "2D" in res.text_content or "WebGL" in res.text_content


def test_t2_f08_02_prefers_reduced_motion_disables_orbit_and_declares_css_e8(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant (E8): prefers-reduced-motion CSS rule is declared and disables auto-orbit/lerp in runtime."""
    from playwright.sync_api import sync_playwright

    web_dir = repo_root / "apps" / "codex_reader" / "web"
    css_texts = [
        p.read_text(encoding="utf-8", errors="replace")
        for p in (web_dir / "src").rglob("*.css")
    ]
    assert any("prefers-reduced-motion: reduce" in txt for txt in css_texts), (
        "apps/codex_reader/web/src CSS missing @media (prefers-reduced-motion: reduce) rule"
    )

    probe_web_static(web_dir, require_dist=True)
    _seed_dag_v2_workspace(isolated_workspace)
    launch_kwargs = resolve_playwright_chromium()

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        page_errors: list[str] = []
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True, **launch_kwargs)
            try:
                context = browser.new_context(reduced_motion="reduce")
                page = context.new_page()
                page.on("pageerror", lambda e: page_errors.append(str(e)))
                page.goto(f"{ui_url}/explore", wait_until="networkidle")
                auth_gate_login(page)
                page.wait_for_load_state("networkidle")

                is_reduced = bool(
                    page.evaluate("() => window.matchMedia('(prefers-reduced-motion: reduce)').matches")
                )
                assert is_reduced is True

                runtime_reduced = bool(
                    page.evaluate(
                        """
                        () => {
                          const el = document.querySelector('[data-reduced-motion], [data-auto-rotate]');
                          const attrReduced = (
                            el?.getAttribute('data-reduced-motion') === 'true'
                            || document.documentElement.getAttribute('data-reduced-motion') === 'true'
                          );
                          const attrAutoRotateOff = el?.getAttribute('data-auto-rotate') === 'false';
                          const appState = window.__DAG_EXPLORER_STATE__;
                          const stateDisabled = Boolean(
                            appState && (appState.reducedMotion === true || appState.autoRotate === false)
                          );
                          return attrReduced || attrAutoRotateOff || stateDisabled;
                        }
                        """
                    )
                )
                assert runtime_reduced is True, (
                    "Explorer app did not expose runtime reduced-motion / autoRotate=false state "
                    "(expected data-reduced-motion='true', data-auto-rotate='false', or "
                    "window.__DAG_EXPLORER_STATE__.autoRotate === false)"
                )

                graph_el = page.locator("canvas, svg").first
                graph_el.wait_for(state="visible", timeout=10000)
                page.wait_for_timeout(250)
                snap1 = graph_el.screenshot()
                page.wait_for_timeout(400)
                snap2 = graph_el.screenshot()
                assert snap1 == snap2, (
                    "Canvas/SVG viewport mutated over 400ms despite prefers-reduced-motion: reduce "
                    "(auto-orbit/lerp appears still active)"
                )
            finally:
                browser.close()

    assert page_errors == []


def test_t2_f08_03_large_graph_over_500_nodes_defaults_to_cluster_focus(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Graphs with >500 nodes default to rung/cluster focus without flooding DOM labels."""
    from playwright.sync_api import sync_playwright

    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)
    graph = make_valid_dag_v2_graph(isolated_workspace)
    for idx in range(510):
        stmt = f"Synthetic node {idx} under cluster focus."
        graph["nodes"].append(
            {
                "schema_version": DAG_V2_SCHEMA_VERSION,
                "id": f"DER-{1000 + idx}",
                "code": f"D4.{1000 + idx}",
                "title": f"Cluster Node {idx}",
                "statement": stmt,
                "statement_sha256": compute_sha256_text(stmt),
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": f"{(idx % 7) + 1}_CLUSTER",
                "holds_on": ["S0_lean_core_host"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        )
    _seed_dag_v2_workspace(isolated_workspace, graph)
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

                assert page.locator("svg, canvas").count() >= 1, (
                    "Expected rendered <svg> or <canvas> explorer element for >500 node graph"
                )
                rendered_labels = page.locator("[data-testid='dag-node-label']").count()
                cluster_focus_count = page.locator(
                    "[data-testid='dag-cluster-focus'], [data-testid='cluster-summary'], "
                    "[data-testid='rung-summary'], [data-cluster-focus='true']"
                ).count()
                assert rendered_labels >= 1 or cluster_focus_count >= 1, (
                    "Expected >=1 rendered DAG label or cluster-focus/rung-summary element "
                    f"for >500 node graph, got rendered_labels={rendered_labels}, "
                    f"cluster_focus_count={cluster_focus_count}"
                )
                assert rendered_labels <= 200, (
                    f"Label flooding detected for >500 node graph: {rendered_labels} labels visible"
                )
            finally:
                browser.close()

    assert page_errors == []


def test_t2_f08_04_rapid_node_selection_abort_controller_prevents_stale_overwrite(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Rapid re-click cancels stale node-detail fetch via AbortController; final panel matches last clicked node."""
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

                def _delay_owe01(route: Any) -> None:
                    if "/api/v2/nodes/OWE-01" in route.request.url:
                        page.wait_for_timeout(400)
                    route.continue_()

                page.route("**/api/v2/nodes/*", _delay_owe01)
                page.goto(f"{ui_url}/explore", wait_until="networkidle")
                auth_gate_login(page)
                page.wait_for_load_state("networkidle")

                node_owe = page.locator("[data-node-id='OWE-01'], button:has-text('OWE-01')").first
                node_der = page.locator("[data-node-id='DER-52'], button:has-text('DER-52')").first
                node_owe.click()
                node_der.click()
                page.wait_for_timeout(600)

                panel = page.locator("[data-testid='node-detail-panel'], aside")
                assert "DER-52" in panel.first.inner_text()
                assert "Lean Core Host Terms" not in panel.first.inner_text()
            finally:
                browser.close()

    assert page_errors == []


def test_t2_f08_05_motivates_bridge_visually_distinct_from_deductive_e4(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant (E4): Non-deductive motivates_bridge edges are rendered visually distinct from deductive edges."""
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

                bridge_el = page.locator("[data-edge-kind='motivates_bridge']")
                deductive_el = page.locator("[data-edge-kind='derives']")
                assert bridge_el.count() >= 1 and deductive_el.count() >= 1
                bridge_dash = bridge_el.first.get_attribute("stroke-dasharray") or ""
                deductive_dash = deductive_el.first.get_attribute("stroke-dasharray") or ""
                assert bridge_dash != deductive_dash or (
                    bridge_el.first.get_attribute("class")
                    != deductive_el.first.get_attribute("class")
                )
            finally:
                browser.close()

    assert page_errors == []


def test_t2_f08_06_nonexistent_node_id_fails_closed_404_not_found_card(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Nonexistent node ID fails closed with API 404 (not route-missing 404) and Not Found UI card."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            overview = client.graph_overview()
            assert overview.status_code != 404, (
                "Pre-implementation guard: /api/v2/graph/overview returned 404; "
                "cannot treat missing v2 API as valid node-404"
            )
            missing = client.get_node("NONEXISTENT-99999")
            assert missing.status_code == 404

        web_dir = repo_root / "apps" / "codex_reader" / "web"
        probe_web_static(web_dir, require_dist=True)
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        res = probe_playwright_page(
            f"{ui_url}/claims/NONEXISTENT-99999",
            auto_login=True,
        )

    assert res.page_errors == ()
    assert "Not Found" in res.text_content
