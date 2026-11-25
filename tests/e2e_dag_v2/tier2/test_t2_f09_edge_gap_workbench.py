"""Tier 2 boundary & adversarial E2E tests for F9 (E1, E2, E4, E5, read-only & human-promotion-firewall)."""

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

from fixtures import (
    make_valid_dag_v2_graph,
    poison_e2_asymmetric_edge_link,
    poison_e5_missing_or_stale_locator,
)
from harness import (
    CodexApiClient,
    probe_web_static,
    resolve_playwright_chromium,
    validate_gap_report,
    validate_gate_receipt,
)

pytestmark = pytest.mark.tier2


def _require_v2_api_mounted(client: CodexApiClient) -> None:
    try:
        overview = client.graph_overview()
    except httpx.HTTPError as exc:
        raise AssertionError(
            f"HTTP transport error on GET /api/v2/graph/overview pre-flight check: {exc}"
        ) from exc
    assert overview.status_code != 404, (
        f"Pre-implementation guard: /api/v2/* endpoints missing "
        f"(GET /api/v2/graph/overview returned {overview.status_code})"
    )


def _post_or_assert(fn: Any, *args: Any, **kwargs: Any) -> Any:
    try:
        return fn(*args, **kwargs)
    except httpx.HTTPError as exc:
        raise AssertionError(
            f"HTTP transport error on unimplemented /api/v2/* POST endpoint: {exc}"
        ) from exc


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


def test_t2_f09_01_read_only_public_mode_disables_mutation_controls(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Read-only public mode disables proposal and mutation controls cleanly."""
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
                page.goto(f"{ui_url}/gaps?mode=readonly", wait_until="networkidle")
                page.wait_for_load_state("networkidle")

                body_text = page.locator("body").inner_text()
                assert "Read-Only" in body_text, (
                    f"Expected 'Read-Only' indicator on /gaps?mode=readonly, got: {body_text[:300]!r}"
                )
                assert any(marker in body_text for marker in ("Gap", "IMG-01", "OWE-01")), (
                    f"Expected Gap Finder content on /gaps?mode=readonly, got: {body_text[:300]!r}"
                )
                assert "Submit Proposal" not in body_text, (
                    "Read-only mode must not render active 'Submit Proposal' control text"
                )

                mutation_btns = page.locator(
                    "button:has-text('Submit Proposal'), button:has-text('Propose'), button:has-text('Fix')"
                )
                btn_count = mutation_btns.count()
                for idx in range(btn_count):
                    assert mutation_btns.nth(idx).is_disabled(), (
                        f"Mutation button #{idx} ({mutation_btns.nth(idx).inner_text()!r}) "
                        "must be disabled in ?mode=readonly"
                    )
            finally:
                browser.close()

    assert console_errors == []
    assert page_errors == []


def test_t2_f09_02_curator_proposal_cannot_bypass_f3_gate_human_firewall(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: Curator proposal cannot bypass F3 gate into APPROVED/DERIVED (human-promotion-firewall)."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            resp = _post_or_assert(
                client.propose_node,
                {
                    "id": "DER-9999",
                    "code": "D4.9999",
                    "title": "Bypass Attempt",
                    "statement": "Attempt to self-promote directly to DERIVED/APPROVED.",
                    "bucket": "DERIVED",
                    "gate_status": "APPROVED",
                    "holds_on": ["S0_lean_core_host"],
                    "snapshot_revision": "rev-0001",
                },
            )
    assert resp.status_code != 404, (
        "Pre-implementation guard: POST /api/v2/proposals/node returned 404"
    )
    if resp.status_code in (200, 201):
        data = resp.json()
        assert data.get("bucket") != "DERIVED", "human-promotion-firewall breach: auto-promoted to DERIVED"
        assert data.get("gate_status") == "QUARANTINED_UNVERIFIED"
    else:
        assert resp.status_code in (400, 403, 422), (
            f"Unexpected status on self-promotion bypass: {resp.status_code} {resp.text[:300]}"
        )


def test_t2_f09_03_e1_empty_edge_terms_docs_blocks_verify_and_surfaces_drawer_gap(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant (E1): Empty edge_terms_docs[] surfaces gap diagnostics on edge drawer and verify fails closed BLOCKED."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            prop_resp = _post_or_assert(
                client.propose_edge,
                {
                    "from_id": "DER-102",
                    "to_id": "IMG-01",
                    "kind": "derives",
                    "terms_applied": ["S0_lean_core_host"],
                    "edge_terms_docs": [],
                    "snapshot_revision": "rev-0001",
                },
            )
            assert prop_resp.status_code != 404, (
                "Pre-implementation guard: POST /api/v2/proposals/edge returned 404"
            )
            assert prop_resp.status_code in (200, 201), (
                f"Expected staged proposal or refusal, got {prop_resp.status_code}: {prop_resp.text[:300]}"
            )
            prop_data = prop_resp.json()
            proposal_id = prop_data["proposal_id"]

            edge_id = prop_data.get("edge_id", "EDGE::DER-102::derives::IMG-01")
            edge_resp = client.get_edge(edge_id)
            assert edge_resp.status_code != 404, (
                "Pre-implementation guard: GET /api/v2/edges/:id returned 404"
            )
            edge_data = CodexApiClient.require_json(edge_resp, expected_status=200)
            assert edge_data.get("edge_terms_docs") == [], (
                f"Expected empty edge_terms_docs on E1 proposal edge, got {edge_data.get('edge_terms_docs')!r}"
            )
            assert edge_data.get("gate_status") in {"BLOCKED", "QUARANTINED_UNVERIFIED"}, (
                f"Expected blocked/quarantined gate_status on empty-doc edge, got {edge_data.get('gate_status')!r}"
            )
            has_gap_diag = (
                bool(edge_data.get("gaps"))
                or bool(edge_data.get("gap_diagnostics"))
                or edge_data.get("gap_kind") in {"UNAPPROVED_EDGE_DOC", "EMPTY_EDGE_TERMS_DOCS"}
                or bool(edge_data.get("missing_evidence"))
            )
            assert has_gap_diag, (
                f"Expected gap diagnostic indicator on GET /api/v2/edges/:id for empty edge_terms_docs[], got {edge_data}"
            )

            verify_resp = _post_or_assert(client.verify_proposal, proposal_id)
            assert verify_resp.status_code != 404, (
                "Pre-implementation guard: POST /api/v2/proposals/:id/verify returned 404"
            )
            receipt = CodexApiClient.require_json(verify_resp, expected_status=200)

    validate_gate_receipt(receipt).raise_if_failed("E1 blocked GateReceipt")
    assert receipt["status"] == "BLOCKED"
    failed_checks = {c["name"] for c in receipt["checks"] if c["status"] != "PASS"}
    assert "EDGE_DOCS_COMPLETE" in failed_checks


def test_t2_f09_04_e2_asymmetric_edge_link_highlighted_in_gap_finder(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant (E2): Asymmetric outgoing/incoming edge link is flagged as ASYMMETRIC_EDGE in Gap Finder."""
    graph = poison_e2_asymmetric_edge_link(make_valid_dag_v2_graph(isolated_workspace))
    _seed_dag_v2_workspace(isolated_workspace, graph)

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            resp = client.get_gaps()
    assert resp.status_code != 404, "Pre-implementation guard: GET /api/v2/gaps returned 404"
    report = CodexApiClient.require_json(resp, expected_status=200)
    validate_gap_report(report).raise_if_failed("E2 GapReport")
    assert any(item["gap_kind"] == "ASYMMETRIC_EDGE" for item in report["gaps"]), (
        f"Expected ASYMMETRIC_EDGE in gaps, got {report['gaps']}"
    )


def test_t2_f09_05_e5_missing_and_hash_mismatched_locator_flagged_in_gap_finder(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant (E5): Missing and hash-mismatched locators emit MISSING_LOCATOR / HASH_MISMATCH in Gap Finder."""
    graph = poison_e5_missing_or_stale_locator(
        make_valid_dag_v2_graph(isolated_workspace),
        isolated_workspace,
        mode="missing",
    )
    rust_witness = isolated_workspace / "code/rust/src/checks/checks_g03/src/retention.rs"
    rust_witness.write_bytes(b"TAMPERED-RUST-WITNESS-E5")
    _seed_dag_v2_workspace(isolated_workspace, graph)

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            resp = client.get_gaps()
    assert resp.status_code != 404, "Pre-implementation guard: GET /api/v2/gaps returned 404"
    report = CodexApiClient.require_json(resp, expected_status=200)
    validate_gap_report(report).raise_if_failed("E5 GapReport")
    kinds = {item["gap_kind"] for item in report["gaps"]}
    assert "MISSING_LOCATOR" in kinds, f"Expected MISSING_LOCATOR in {kinds}"
    assert "HASH_MISMATCH" in kinds, f"Expected HASH_MISMATCH in {kinds}"


def test_t2_f09_06_e4_motivates_bridge_sole_support_blocked_from_derived(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant (E4): A node supported solely by motivates_bridge cannot pass gate for DERIVED promotion."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            prop_resp = _post_or_assert(
                client.propose_edge,
                {
                    "from_id": "DER-102",
                    "to_id": "IMG-01",
                    "kind": "motivates_bridge",
                    "is_deductive": False,
                    "promote_target_to": "DERIVED",
                    "terms_applied": [],
                    "edge_terms_docs": [],
                    "snapshot_revision": "rev-0001",
                },
            )
            assert prop_resp.status_code != 404, (
                "Pre-implementation guard: POST /api/v2/proposals/edge returned 404"
            )
            if prop_resp.status_code in (200, 201):
                proposal_id = prop_resp.json()["proposal_id"]
                verify_resp = _post_or_assert(client.verify_proposal, proposal_id)
                assert verify_resp.status_code != 404, (
                    "Pre-implementation guard: POST /api/v2/proposals/:id/verify returned 404"
                )
                receipt = CodexApiClient.require_json(verify_resp, expected_status=200)
                validate_gate_receipt(receipt).raise_if_failed(
                    "F9 motivates_bridge sole support receipt"
                )
                assert receipt["status"] == "BLOCKED"
            else:
                assert prop_resp.status_code in (400, 422)
