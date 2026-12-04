"""Tier 1 E2E tests for F10: LLM-Native Views, Bounded Context Packets & Programmatic APIs."""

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
    compute_sha256_bytes,
    probe_web_static,
    resolve_playwright_chromium,
    run_python_module,
    validate_hybrid_search_result,
)
from harness.contracts import is_utc_iso_timestamp

pytestmark = pytest.mark.tier1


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


def _write_atlas_export_bundle(
    export_dir: Path,
    *,
    snapshot_revision: str = "abcd1234",
    cards: list[dict[str, Any]],
) -> None:
    export_dir.mkdir(parents=True, exist_ok=True)
    cards_bytes = (
        "\n".join(json.dumps(c, ensure_ascii=False) for c in cards) + ("\n" if cards else "")
    ).encode("utf-8")
    empty_bytes = b""

    (export_dir / "result_cards.jsonl").write_bytes(cards_bytes)
    (export_dir / "vertex_ai_sections.jsonl").write_bytes(empty_bytes)
    (export_dir / "vertex_ai_chunks.jsonl").write_bytes(empty_bytes)
    (export_dir / "vertex_ai_manifest.jsonl").write_bytes(empty_bytes)

    summary = {
        "snapshot_revision": snapshot_revision,
        "declared_input_scope": "e2e_f10_test_bundle",
        "total_result_cards": len(cards),
        "total_exported_sections": 0,
        "total_exported_chunks": 0,
        "manifest_rows": 0,
        "result_cards_jsonl_sha256": compute_sha256_bytes(cards_bytes),
        "sections_jsonl_sha256": compute_sha256_bytes(empty_bytes),
        "chunks_jsonl_sha256": compute_sha256_bytes(empty_bytes),
        "manifest_jsonl_sha256": compute_sha256_bytes(empty_bytes),
    }
    (export_dir / "export_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")


def _make_atlas_card(
    result_id: str,
    *,
    snapshot_revision: str = "abcd1234",
    title: str = "Retention State Bit Separation",
    statement: str = "Under S0_lean_core_host, retention bits separate distinct records.",
    holds_on_defs: dict[str, list[dict[str, Any]]] | None = None,
) -> dict[str, Any]:
    defs = holds_on_defs or {
        "S0_lean_core_host": [
            {
                "supplier_id": "OWE-01",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "statement": "Finite Lean 4.33.0 operational host terms.",
            }
        ]
    }
    return {
        "snapshot_revision": snapshot_revision,
        "claim_version": snapshot_revision,
        "result_id": result_id,
        "code": f"D4.{result_id}",
        "title": title,
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "effective_status": "VERIFIED",
        "tripartite_classification": "LOCAL_THEOREM",
        "human_reviewed": True,
        "statement": statement,
        "holds_on": list(defs.keys()),
        "holds_on_definitions": defs,
        "defines_terms": [],
        "discharged_by": [],
        "incoming_dependencies": [],
        "outgoing_dependencies": [],
        "inference_steps": [],
        "motivation_links": [],
        "lean_module": "OmegaCodex.RetentionState",
        "lean_file": "lean/OmegaCodex/RetentionState.lean",
        "lean_theorems": ["retention_bit_sound"],
        "lean_receipt": "dag/v2/receipts/lean_der52.json",
        "rust_checks": ["checks_g03::test_retention_state_bit"],
        "rust_modules": ["checks_g03"],
        "doc_refs": ["dag/v2/evidence/der52_note.md"],
        "verification_mode": "LEAN4_AND_RUST",
        "receipt_binding_scope": "local",
        "evidence_state": {
            "lean_source_present": True,
            "lean_receipt_present": True,
            "lean_receipt_verified": True,
            "rust_check_registered": True,
            "rust_current_receipt": True,
            "missing_registered_rust_paths": [],
            "gated_execution_summary": "RUST_CURRENT",
        },
        "source_spans": ["dag/v2/evidence/der52_note.md:1-3"],
        "negative_witnesses": [],
        "counterexamples_and_excluded_scope": ["Outside finite closure."],
    }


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


def test_t1_f10_01_atlas_cli_build_packet_respects_budget_and_snapshot(
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: apps.codex_search.atlas CLI build-packet respects token budget and pins snapshot revision."""
    export_dir = tmp_path / "export"
    db_path = tmp_path / "omega_memory.sqlite3"
    _write_atlas_export_bundle(
        export_dir,
        snapshot_revision="abcd1234",
        cards=[_make_atlas_card("DER-52", snapshot_revision="abcd1234")],
    )

    run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "build-db", "--export-dir", str(export_dir)),
        cwd=repo_root,
    ).require_ok("atlas memory build-db")

    pkt_res = run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "build-packet", "DER-52", "--token-budget", "3000"),
        cwd=repo_root,
    ).require_ok("atlas memory build-packet")

    packet = pkt_res.json()
    assert packet["snapshot_revision"] == "abcd1234"
    assert packet["estimated_tokens_used"] <= 3000
    assert packet["budget_status"] == "COMPLETE_WITHIN_BUDGET"
    included_ids = {c["result_id"] for c in packet["included_result_cards"]}
    assert "DER-52" in included_ids
    assert "S0_lean_core_host" in packet["included_term_definitions"]


def test_t1_f10_02_http_build_packet_returns_closure_and_holds_on_terms(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: POST /api/v2/packets/build returns token-budgeted closure packet with holds_on terms."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            packet = CodexApiClient.require_json(
                _post_or_assert(
                    client.build_packet,
                    {"question": "DER-52", "token_budget": 3000},
                ),
                expected_status=200,
            )

    assert packet["estimated_tokens_used"] <= 3000
    assert isinstance(packet.get("snapshot_revision"), str) and packet["snapshot_revision"].strip()
    terms = packet.get("included_term_definitions", {})
    assert "S0_lean_core_host" in terms and "S4_retention_state_bit" in terms


def test_t1_f10_03_http_hybrid_search_rrf_passes_validator(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: POST /api/v2/search/hybrid returns snapshot-pinned RRF results passing validate_hybrid_search_result."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            result = CodexApiClient.require_json(
                _post_or_assert(
                    client.search_hybrid,
                    {"query": "retention state", "subject": "68Q45", "limit": 5},
                ),
                expected_status=200,
            )

    validate_hybrid_search_result(result, expected_subject="68Q45").raise_if_failed("F10 RRF search")
    assert any(hit["claim_id"] == "DER-52" for hit in result["hits"])


def test_t1_f10_04_http_claim_lease_returns_q1_to_q4_lease(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: POST /api/v2/leases/claim claims a bounded work-queue lease in Q1-Q4."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            resp = _post_or_assert(
                client.claim_lease,
                {
                    "target_id": "IMG-01",
                    "queue": "Q4",
                    "agent_id": "worker-e2e-01",
                    "ttl_seconds": 300,
                },
            )
            assert resp.status_code in (200, 201), (
                f"POST /api/v2/leases/claim returned {resp.status_code}: {resp.text[:300]}"
            )
            lease = resp.json()

    assert lease["target_id"] == "IMG-01"
    assert lease["queue"] in {"Q1", "Q2", "Q3", "Q4"}
    assert isinstance(lease.get("lease_id"), str) and lease["lease_id"].strip()
    assert isinstance(lease.get("snapshot_revision"), str) and lease["snapshot_revision"].strip()
    assert is_utc_iso_timestamp(lease.get("expires_at_utc"))


def test_t1_f10_05_sse_chat_and_generative_ui_compact_widgets(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: POST /api/v2/chat streams grounded SSE events and /generative_ui exposes <=450px compact widgets."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            events = _post_or_assert(
                client.stream_chat,
                {
                    "query": "Summarize DER-52 and its recorded terms.",
                    "provider": "local_index",
                    "active_claim_id": "DER-52",
                },
                path="/api/v2/chat",
            )
            with httpx.Client(base_url=api_url, timeout=10.0) as raw:
                gen_resp = raw.get("/generative_ui", params={"claim_id": "DER-52"})

    kinds = [
        (ev.data.get("type") if isinstance(ev.data, dict) else ev.event)
        for ev in events
    ]
    for required in ("THOUGHT", "META", "CITATION", "FINAL_RESPONSE", "SUGGESTION", "DONE"):
        assert required in kinds, f"SSE stream missing {required!r}; got {kinds}"
    assert kinds[-1] == "DONE"

    assert gen_resp.status_code == 200, (
        f"GET /generative_ui returned {gen_resp.status_code}: {gen_resp.text[:300]}"
    )
    gen_body = gen_resp.text
    assert "450px" in gen_body or "max-w" in gen_body, (
        "Expected compact <=450px generative_ui widget container"
    )


def test_t1_f10_06_algebrica_ai_quick_launcher_opens_scoped_chat(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Algebrica AI quick-launchers open grounded ChatPanel scoped to activeClaimId."""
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
                page.goto(f"{ui_url}/claims/DER-52", wait_until="networkidle")
                auth_gate_login(page)

                launcher = page.locator(
                    "button[data-testid='ai-quick-launcher'], button:has-text('Ask AI')"
                )
                launcher.first.wait_for(state="visible", timeout=10000)
                assert launcher.count() >= 1, "Missing Algebrica AI quick-launcher button on claim view"
                launcher.first.click()

                chat_aside = page.locator("aside[aria-label='Grounded Codex Chat']")
                chat_aside.wait_for(state="visible", timeout=5000)
                assert "DER-52" in chat_aside.inner_text()
            finally:
                browser.close()

    assert page_errors == []
