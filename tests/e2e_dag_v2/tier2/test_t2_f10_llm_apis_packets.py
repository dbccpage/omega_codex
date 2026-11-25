"""Tier 2 boundary & adversarial E2E tests for F10 (E7, E10, budget overflow, snapshot errors, empty SSE)."""

from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
import inspect
import json
from pathlib import Path
import sqlite3
import threading
from typing import Any

import httpx
import pytest

from fixtures import make_valid_dag_v2_graph
from harness import (
    CodexApiClient,
    compute_sha256_bytes,
    compute_sha256_text,
    query_sqlite_fts_filtered,
    run_python_module,
    upsert_dag_v2_sqlite,
    validate_hybrid_search_result,
)
from harness.contracts import DAG_V2_SCHEMA_VERSION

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
        "declared_input_scope": "e2e_f10_tier2_bundle",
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
    statement: str = "Retention state bit separation theorem under finite closure.",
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


def test_t2_f10_01_e7_pre_limit_subject_filter_behind_205_decoys_and_single_snapshot(
    sqlite_dag_db: sqlite3.Connection,
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant (E7): Subject filtering happens pre-LIMIT behind 205 decoys and pins a single snapshot."""
    graph_v1 = make_valid_dag_v2_graph(isolated_workspace)
    graph_v2 = make_valid_dag_v2_graph(isolated_workspace)
    graph_v2["snapshot_revision"] = "rev-0002"

    for i in range(205):
        stmt = f"retention retention retention decoy {i}"
        graph_v2["nodes"].append(
            {
                "schema_version": DAG_V2_SCHEMA_VERSION,
                "id": f"DER-DEC-{i:03d}",
                "code": f"D4.DEC{i:03d}",
                "title": "Retention Retention Decoy",
                "statement": stmt,
                "statement_sha256": compute_sha256_text(stmt),
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
                "holds_on": ["S0_lean_core_host"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "03B38"}],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        )
    target_stmt = "Clinical retention protocol under biostatistics terms."
    graph_v2["nodes"].append(
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "id": "DER-BIO-01",
            "code": "D4.BIO01",
            "title": "Clinical Biostatistics Target",
            "statement": target_stmt,
            "statement_sha256": compute_sha256_text(target_stmt),
            "bucket": "DERIVED",
            "status_detail": "LEAN4_VERIFIED",
            "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
            "holds_on": ["S0_lean_core_host"],
            "defines_terms": [],
            "subjects": [{"system": "MeSH", "code": "biostatistics"}],
            "outgoing_edge_ids": [],
            "incoming_edge_ids": [],
            "artifacts": [],
            "revision": 1,
            "gate_status": "APPROVED",
        }
    )

    upsert_dag_v2_sqlite(sqlite_dag_db, graph_v1, snapshot_revision="rev-0001", snapshot_seq=1)
    upsert_dag_v2_sqlite(sqlite_dag_db, graph_v2, snapshot_revision="rev-0002", snapshot_seq=2)
    hits = query_sqlite_fts_filtered(
        sqlite_dag_db,
        "retention",
        subject_code="biostatistics",
        limit=5,
    )
    assert [h["claim_id"] for h in hits] == ["DER-BIO-01"]
    assert all(h["snapshot_revision"] == "rev-0002" for h in hits)

    _seed_dag_v2_workspace(isolated_workspace, graph_v2)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            resp = _post_or_assert(
                client.search_hybrid,
                {"query": "retention", "subject": "biostatistics", "limit": 5},
            )
    assert resp.status_code != 404, (
        "Pre-implementation guard: POST /api/v2/search/hybrid returned 404"
    )
    data = CodexApiClient.require_json(resp, expected_status=200)
    validate_hybrid_search_result(data, expected_subject="biostatistics").raise_if_failed("E7 HTTP")
    assert any(hit["claim_id"] == "DER-BIO-01" for hit in data["hits"])


def test_t2_f10_02_e10_optimistic_concurrency_stale_snapshot_revision_409(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant (E10): Stale (claim_id, snapshot_revision) proposal conflict returns HTTP 409 Conflict."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    graph["snapshot_revision"] = "rev-0002"
    for node in graph["nodes"]:
        if node["id"] == "DER-52":
            node["revision"] = 2
    _seed_dag_v2_workspace(isolated_workspace, graph)

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            resp = _post_or_assert(
                client.propose_node,
                {
                    "claim_id": "DER-52",
                    "id": "DER-52",
                    "snapshot_revision": "rev-0001",
                    "expected_revision": 1,
                    "title": "Stale Revision Update",
                    "statement": "Update racing against newer snapshot rev-0002.",
                    "holds_on": ["S0_lean_core_host"],
                },
            )
    assert resp.status_code != 404, (
        "Pre-implementation guard: POST /api/v2/proposals/node returned 404"
    )
    assert resp.status_code == 409, (
        f"Expected HTTP 409 Conflict on stale snapshot_revision, got {resp.status_code}: {resp.text[:300]}"
    )


def test_t2_f10_03_e10_active_work_queue_lease_blocks_duplicate_worker_409(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant (E10): Active work-queue lease blocks competing worker claim with HTTP 409 Conflict."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            resp1 = _post_or_assert(
                client.claim_lease,
                {"target_id": "IMG-01", "queue": "Q4", "agent_id": "worker-1", "ttl_seconds": 300},
            )
            assert resp1.status_code != 404, (
                "Pre-implementation guard: POST /api/v2/leases/claim returned 404"
            )
            assert resp1.status_code in (200, 201)

            resp2 = _post_or_assert(
                client.claim_lease,
                {"target_id": "IMG-01", "queue": "Q4", "agent_id": "worker-2", "ttl_seconds": 300},
            )
    assert resp2.status_code == 409, (
        f"Expected HTTP 409 on duplicate lease claim, got {resp2.status_code}: {resp2.text[:300]}"
    )


def test_t2_f10_04_token_budget_overflow_truncation_and_invalid_budget_refusal(
    repo_root: Path,
    tmp_path: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: Oversized atomic bundle emits INSUFFICIENT_CONTEXT_BUDGET <=4000; 0 and 4001 budgets fail closed."""
    export_dir = tmp_path / "export_overflow"
    db_path = tmp_path / "overflow.sqlite3"
    huge_def = " ".join(["operational"] * 4200)
    card = _make_atlas_card(
        "DER-99",
        snapshot_revision="beef1234",
        holds_on_defs={
            "S_huge_term": [
                {
                    "supplier_id": "OWE-99",
                    "status_detail": "SUPPLIED_HOST_TERMS",
                    "statement": huge_def,
                }
            ]
        },
    )
    _write_atlas_export_bundle(export_dir, snapshot_revision="beef1234", cards=[card])

    run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "build-db", "--export-dir", str(export_dir)),
        cwd=repo_root,
    ).require_ok("atlas build-db for overflow")

    pkt_res = run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "build-packet", "DER-99", "--token-budget", "4000"),
        cwd=repo_root,
    ).require_ok("atlas build-packet oversized")
    packet = pkt_res.json()
    assert packet["budget_status"] == "INSUFFICIENT_CONTEXT_BUDGET"
    assert packet["included_result_cards"] == []
    assert packet["estimated_tokens_used"] <= 4000
    assert packet["omitted_count"] >= 1
    assert any(item["id"] == "DER-99" for item in packet["omitted_by_budget"])

    for bad_budget in ("0", "4001"):
        bad_cli = run_python_module(
            "apps.codex_search.atlas",
            ("memory", "--db", str(db_path), "build-packet", "DER-99", "--token-budget", bad_budget),
            cwd=repo_root,
        )
        assert bad_cli.returncode != 0, f"CLI accepted invalid token budget {bad_budget}"

    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            baseline = _post_or_assert(
                client.build_packet,
                {"question": "DER-52", "token_budget": 3000},
            )
            assert baseline.status_code != 404, (
                "Pre-implementation guard: POST /api/v2/packets/build returned 404"
            )
            for bad_budget_int in (0, 4001):
                bad_http = _post_or_assert(
                    client.build_packet,
                    {"question": "DER-52", "token_budget": bad_budget_int},
                )
                assert bad_http.status_code in (400, 422), (
                    f"Expected 400/422 for token_budget={bad_budget_int}, got {bad_http.status_code}"
                )


def test_t2_f10_05_unknown_or_unpinned_snapshot_revision_rejected_fail_closed(
    repo_root: Path,
    tmp_path: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: Unknown snapshot_revision is rejected fail-closed by CLI and HTTP APIs."""
    export_dir = tmp_path / "export_snap"
    db_path = tmp_path / "snap.sqlite3"
    _write_atlas_export_bundle(
        export_dir,
        snapshot_revision="abcd1234",
        cards=[_make_atlas_card("DER-52", snapshot_revision="abcd1234")],
    )
    run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "build-db", "--export-dir", str(export_dir)),
        cwd=repo_root,
    ).require_ok("atlas build-db for snapshot check")

    bad_cli = run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "build-packet", "DER-52", "--snapshot", "ffff9999"),
        cwd=repo_root,
    )
    assert bad_cli.returncode not in (0, 2), (
        f"Expected fail-closed non-zero refusal (rc != 2) on unknown snapshot, got rc={bad_cli.returncode}: {bad_cli.stderr}"
    )

    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            base_search = _post_or_assert(client.search_hybrid, {"query": "DER-52"})
            assert base_search.status_code != 404, (
                "Pre-implementation guard: POST /api/v2/search/hybrid returned 404"
            )
            bad_search = _post_or_assert(
                client.search_hybrid,
                {"query": "DER-52", "snapshot_revision": "rev-unknown-9999"},
            )
            assert bad_search.status_code in (400, 404, 422)

            base_pkt = _post_or_assert(
                client.build_packet,
                {"question": "DER-52", "token_budget": 3000},
            )
            assert base_pkt.status_code != 404, (
                "Pre-implementation guard: POST /api/v2/packets/build returned 404"
            )
            bad_pkt = _post_or_assert(
                client.build_packet,
                {"question": "DER-52", "token_budget": 3000, "snapshot_revision": "rev-unknown-9999"},
            )
            assert bad_pkt.status_code in (400, 404, 422)


def test_t2_f10_06_empty_blank_sse_chat_fails_visibly_no_fabricated_response(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: Empty/blank /api/v2/chat SSE query emits ERROR + DONE with zero fabricated FINAL_RESPONSE."""
    _seed_dag_v2_workspace(isolated_workspace)
    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            events = _post_or_assert(
                client.stream_chat,
                {"query": "   ", "provider": "local_index"},
                path="/api/v2/chat",
            )

    kinds = [
        (ev.data.get("type") if isinstance(ev.data, dict) else ev.event)
        for ev in events
    ]
    assert "ERROR" in kinds, f"Expected ERROR event for blank query, got {kinds}"
    assert kinds[-1] == "DONE", f"Expected trailing DONE event, got {kinds}"
    assert "FINAL_RESPONSE" not in kinds, (
        f"Blank query must never fabricate FINAL_RESPONSE: {events}"
    )
