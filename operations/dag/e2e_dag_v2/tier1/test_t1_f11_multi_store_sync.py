"""Tier 1 opaque-box E2E tests for F11: Unified Multi-Store Sync & Storage Architecture."""

from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
import inspect
import json
from pathlib import Path
import sqlite3
import threading
from typing import Any

import pytest

from fixtures import (
    make_oversized_payload,
    make_taxonomy_manifest,
    make_valid_dag_v2_graph,
    make_valid_gate_receipt,
)
from harness import (
    BLOB_HEAD_EXCERPT_BYTES,
    CodexApiClient,
    build_blob_record,
    compute_sha256_bytes,
    inspect_sql_migrations,
    isolated_temp_postgres_db,
    query_sqlite_fts_filtered,
    require_pg_dsn,
    run_python_module,
    upsert_dag_v2_sqlite,
    validate_blob_truncation_envelope,
)

pytestmark = pytest.mark.tier1


def _write_minimal_atlas_export_bundle(export_dir: Path, snapshot_revision: str) -> None:
    """Create a valid minimal export bundle accepted by `apps.codex_search.atlas memory build-db`."""
    export_dir.mkdir(parents=True, exist_ok=True)
    card = {
        "result_id": "DER-52",
        "code": "D4.52",
        "title": "Retention State Bit Separation",
        "statement": "Under S0_lean_core_host, L1 retention state bits separate distinct records.",
        "tripartite_classification": "PERFECTED",
        "bucket": "DERIVED",
        "status": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "effective_status": "ESTABLISHED",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "place": 4,
        "holds_on": ["S0_lean_core_host"],
        "defines_terms": ["M1_carrier_multiplicity"],
        "discharged_by": [],
        "evidence_state": {},
        "lean_theorems": ["retention_bit_sound"],
        "rust_checks": [],
        "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
        "subject_taxonomy": {
            "topic_review": "REVIEWED",
            "claim_role": "theorem",
            "role_basis": "lean4",
            "descriptive_slug": "retention-state-bit",
            "primary_subject": {
                "key": "msc:68Q45",
                "system": "MSC2020",
                "code": "68Q45",
                "label": "finite-state-behavior",
                "role": "primary",
            },
            "secondary_subjects": [],
        },
        "verification_types": ["formally_checked"],
        "human_reviewed": True,
        "snapshot_revision": snapshot_revision,
        "record_sha256": compute_sha256_bytes(b"DER-52"),
        "source_paths": ["dag/v2/evidence/der52_note.md"],
        "inference_steps": [],
        "motivation_links": [],
        "evidence_links": [],
    }
    cards_bytes = (json.dumps(card) + "\n").encode("utf-8")
    manifest_bytes = (json.dumps({"path": "dag/v2/evidence/der52_note.md", "snapshot_revision": snapshot_revision}) + "\n").encode("utf-8")

    (export_dir / "result_cards.jsonl").write_bytes(cards_bytes)
    (export_dir / "vertex_ai_sections.jsonl").write_bytes(b"")
    (export_dir / "vertex_ai_chunks.jsonl").write_bytes(b"")
    (export_dir / "vertex_ai_manifest.jsonl").write_bytes(manifest_bytes)

    summary = {
        "snapshot_revision": snapshot_revision,
        "declared_input_scope": "e2e_f11_test",
        "total_result_cards": 1,
        "total_exported_sections": 0,
        "total_exported_chunks": 0,
        "manifest_rows": 1,
        "result_cards_jsonl_sha256": compute_sha256_bytes(cards_bytes),
        "sections_jsonl_sha256": compute_sha256_bytes(b""),
        "chunks_jsonl_sha256": compute_sha256_bytes(b""),
        "manifest_jsonl_sha256": compute_sha256_bytes(manifest_bytes),
    }
    (export_dir / "export_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")


def _materialize_dag_v2_workspace(workspace: Path, graph: dict[str, Any]) -> Path:
    dag_root = workspace / "dag" / "v2"
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts", "schemas"):
        (dag_root / sub).mkdir(parents=True, exist_ok=True)
    (dag_root / "manifest.json").write_text(
        json.dumps(
            {
                "schema_version": graph["schema_version"],
                "snapshot_revision": graph["snapshot_revision"],
                "node_ids": [n["id"] for n in graph["nodes"]],
                "edge_ids": [e["edge_id"] for e in graph["edges"]],
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    for node in graph["nodes"]:
        (dag_root / "nodes" / f"{node['id']}.json").write_text(
            json.dumps(node, indent=2), encoding="utf-8"
        )
    for edge in graph["edges"]:
        safe_edge = edge["edge_id"].replace("::", "__")
        (dag_root / "edges" / f"{safe_edge}.json").write_text(
            json.dumps(edge, indent=2), encoding="utf-8"
        )
        for doc in edge.get("edge_terms_docs", []):
            (dag_root / "terms_docs" / f"{doc['doc_id']}.json").write_text(
                json.dumps(doc, indent=2), encoding="utf-8"
            )
    (dag_root / "receipts" / "lean_der52.json").write_text(
        json.dumps(make_valid_gate_receipt("DER-52", "node"), indent=2),
        encoding="utf-8",
    )
    (dag_root / "receipts" / "rust_der52.json").write_text(
        json.dumps(make_valid_gate_receipt("DER-52", "node"), indent=2),
        encoding="utf-8",
    )
    tax_dir = workspace / "dag" / "taxonomy"
    tax_dir.mkdir(parents=True, exist_ok=True)
    (tax_dir / "vocabulary.json").write_text(
        json.dumps(make_taxonomy_manifest(), indent=2), encoding="utf-8"
    )
    return dag_root


@contextmanager
def _start_real_codex_server(workspace: Path, port: int) -> Iterator[str]:
    from apps.codex_reader.chat_api.entrypoints.server import create_server

    preview_dir = workspace / "apps" / "codex_reader" / "web" / "public" / "preview"
    preview_dir.mkdir(parents=True, exist_ok=True)
    if not (preview_dir / "manifest.json").is_file():
        (preview_dir / "manifest.json").write_text(
            json.dumps({"git_revision": "rev-0001", "node_count": 0, "open_obligation_count": 0}),
            encoding="utf-8",
        )
    if not (preview_dir / "claims.json").is_file():
        (preview_dir / "claims.json").write_text("[]", encoding="utf-8")
    if not (preview_dir / "atlas_sections.json").is_file():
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


def test_t1_f11_01_sqlite_fts5_dag_v2_sync_and_atlas_cli_search(
    sqlite_dag_db: sqlite3.Connection,
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: SQLite FTS5 stores DAG v2 nodes/edges/docs/locators and apps.codex_search.atlas searches cleanly."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    upsert_dag_v2_sqlite(sqlite_dag_db, graph, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)

    claims_cnt = sqlite_dag_db.execute("SELECT COUNT(*) FROM claims").fetchone()[0]
    edges_cnt = sqlite_dag_db.execute("SELECT COUNT(*) FROM edge_transitions").fetchone()[0]
    docs_cnt = sqlite_dag_db.execute("SELECT COUNT(*) FROM edge_terms_docs").fetchone()[0]
    locs_cnt = sqlite_dag_db.execute("SELECT COUNT(*) FROM artifact_locators WHERE owner_id = 'DER-52'").fetchone()[0]
    assert claims_cnt == len(graph["nodes"])
    assert edges_cnt == len(graph["edges"])
    assert docs_cnt >= 2
    assert locs_cnt == 9

    hits = query_sqlite_fts_filtered(sqlite_dag_db, "retention", subject_code="68Q45")
    assert any(h["claim_id"] == "DER-52" for h in hits)

    export_dir = tmp_path / "atlas_export"
    db_path = tmp_path / "omega_memory.sqlite3"
    _write_minimal_atlas_export_bundle(export_dir, "a" * 40)

    run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "build-db", "--export-dir", str(export_dir)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F11 atlas memory build-db")

    search_res = run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "search", "retention", "--subject", "68Q45"),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F11 atlas memory search")
    payload = search_res.json()
    assert payload.get("snapshot_revision") == "a" * 40
    assert any(c.get("result_id") == "DER-52" for c in payload.get("result_card_hits", []))


def test_t1_f11_02_pg16_pgvector_sql_migrations_pr572_and_dag_v2_contracts(
    repo_root: Path,
) -> None:
    """Invariant: PG16/pgvector omega_memory + codex_reader SQL includes PR #572 and DAG v2 tables."""
    reader_sql = sorted((repo_root / "apps" / "codex_reader" / "sql" / "migrations").glob("*.sql"))
    omega_sql = repo_root / "apps" / "codex_search" / "atlas" / "supabase_research_memory_schema.sql"
    all_sql = [*reader_sql, omega_sql]

    report = inspect_sql_migrations(all_sql)
    assert report["has_enable_rls"] is True
    assert report["has_security_invoker"] is True
    assert report["has_search_path_empty"] is True
    assert report["has_snapshot_seq"] is True, "Missing PR #572 snapshot_seq in SQL migrations"
    assert report["has_hybrid_filtered"] is True, "Missing PR #572 hybrid_search_claims_filtered RPC"
    assert report["has_edge_transitions"] is True, "Missing edge_transitions table in SQL migrations"
    assert report["has_edge_terms_docs"] is True, "Missing edge_terms_docs table in SQL migrations"

    combined_lower = "\n".join(p.read_text(encoding="utf-8") for p in all_sql).lower()
    assert "artifact_locators" in combined_lower, "Missing artifact_locators table in SQL migrations"
    assert "source_triage_registry" in combined_lower, "Missing source_triage_registry table in SQL migrations"


def test_t1_f11_03_isolated_pg_migration_verifier_cli_and_temp_db_e12(
    repo_root: Path,
    isolated_workspace: Path,
    ephemeral_pg_uri: str,
) -> None:
    """Invariant (E12): PR #572 PG migration verifier and isolated temp DB apply/reapply cleanly."""
    del ephemeral_pg_uri
    verifier = repo_root / "apps" / "codex_search" / "atlas" / "verify_postgres_schema_migration.py"
    workflow_doc = repo_root / "apps" / "codex_search" / "GEMINI_RESEARCH_MEMORY_WORKFLOW.md"
    assert verifier.is_file(), f"PR #572 migration verifier missing: {verifier}"
    assert workflow_doc.is_file(), f"PR #572 workflow doc missing: {workflow_doc}"

    dsn = require_pg_dsn()
    res = run_python_module(
        "apps.codex_search.atlas.verify_postgres_schema_migration",
        ("--postgres-uri", dsn, "--ephemeral"),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F11 verify_postgres_schema_migration --ephemeral")
    assert res.returncode == 0

    with isolated_temp_postgres_db(dsn, use_target_db_directly=False) as temp_dsn:
        import psycopg

        omega_sql = (repo_root / "apps" / "codex_search" / "atlas" / "supabase_research_memory_schema.sql").read_text(
            encoding="utf-8"
        )
        reader_sqls = sorted((repo_root / "apps" / "codex_reader" / "sql" / "migrations").glob("*.sql"))
        with psycopg.connect(temp_dsn, autocommit=True) as conn:
            conn.execute(
                """
                DO $$
                BEGIN
                    IF to_regprocedure('auth.uid()') IS NULL THEN
                        CREATE SCHEMA IF NOT EXISTS auth;
                        CREATE FUNCTION auth.uid() RETURNS uuid
                        LANGUAGE sql STABLE AS $fn$ SELECT NULL::uuid $fn$;
                    END IF;
                END
                $$;
                """
            )
            for _ in range(2):
                conn.execute(omega_sql)
                for sql_file in reader_sqls:
                    conn.execute(sql_file.read_text(encoding="utf-8"))
            row = conn.execute(
                "SELECT routine_name FROM information_schema.routines "
                "WHERE routine_schema = 'omega_memory' AND routine_name = 'hybrid_search_claims_filtered'"
            ).fetchone()
            assert row is not None, "Expected hybrid_search_claims_filtered in isolated temp PG DB"


def test_t1_f11_04_vercel_blob_private_cas_and_upstash_redis_adapter_contracts(
    repo_root: Path,
) -> None:
    """Invariant: real Vercel Blob (access: 'private') CAS & Upstash Redis/Global Config adapters exist."""
    search_roots = [repo_root / "apps" / "codex_reader", repo_root / "apps" / "codex_search"]
    candidate_files = [
        p
        for root in search_roots
        for ext in ("*.py", "*.ts", "*.tsx")
        for p in root.rglob(ext)
        if "node_modules" not in p.parts and "__pycache__" not in p.parts
    ]
    vercel_blob_files = [
        p
        for p in candidate_files
        if "vercel" in p.name.lower() or "vercel_blob" in p.read_text(encoding="utf-8", errors="replace").lower()
    ]
    upstash_files = [
        p
        for p in candidate_files
        if "upstash" in p.name.lower()
        or "redis" in p.name.lower()
        or "upstash" in p.read_text(encoding="utf-8", errors="replace").lower()
    ]
    assert vercel_blob_files, (
        "Missing Vercel Blob CAS adapter module under apps/codex_reader or apps/codex_search"
    )
    assert upstash_files, (
        "Missing Upstash Redis / Global Config adapter module under apps/codex_reader or apps/codex_search"
    )

    blob_texts = "\n".join(p.read_text(encoding="utf-8", errors="replace") for p in vercel_blob_files)
    assert "private" in blob_texts.lower(), "Vercel Blob adapter must enforce access: 'private'"
    assert "access: 'public'" not in blob_texts and 'access: "public"' not in blob_texts


def test_t1_f11_05_cross_store_snapshot_parity_sqlite_vs_preview_and_api(
    sqlite_dag_db: sqlite3.Connection,
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: SQLite FTS5, preview JSON manifest, and /api/v2/graph/overview agree on snapshot counts."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    upsert_dag_v2_sqlite(sqlite_dag_db, graph, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)

    preview_dir = isolated_workspace / "apps" / "codex_reader" / "web" / "public" / "preview"
    preview_dir.mkdir(parents=True, exist_ok=True)
    manifest = {
        "git_revision": "rev-0001",
        "snapshot_seq": 1,
        "node_count": len(graph["nodes"]),
        "edge_count": len(graph["edges"]),
        "open_obligation_count": sum(1 for n in graph["nodes"] if n["bucket"] in {"OWED", "IMAGINED"}),
    }
    (preview_dir / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
    (preview_dir / "claims.json").write_text("[]", encoding="utf-8")
    (preview_dir / "atlas_sections.json").write_text("[]", encoding="utf-8")

    sqlite_nodes = sqlite_dag_db.execute("SELECT COUNT(*) FROM claims WHERE snapshot_revision = 'rev-0001'").fetchone()[0]
    sqlite_edges = sqlite_dag_db.execute(
        "SELECT COUNT(*) FROM edge_transitions WHERE snapshot_revision = 'rev-0001'"
    ).fetchone()[0]
    assert sqlite_nodes == manifest["node_count"]
    assert sqlite_edges == manifest["edge_count"]

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            resp = client.graph_overview()
            overview = CodexApiClient.require_json(resp, expected_status=200)
            api_nodes = overview.get("nodes", [])
            api_edges = overview.get("edges", [])
            assert len(api_nodes) == sqlite_nodes
            assert len(api_edges) == sqlite_edges


def test_t1_f11_06_e6_oversized_blob_truncation_and_sqlite_cas_roundtrip(
    sqlite_dag_db: sqlite3.Connection,
) -> None:
    """Invariant (E6): >256 KB blob stores <=8 KB excerpt with body_omitted=True/is_truncated=True in SQLite."""
    raw_bytes = make_oversized_payload()
    blob_rec = build_blob_record("storage/blobs/e6_large.bin", raw_bytes, content_type="text/markdown")
    validate_blob_truncation_envelope(blob_rec, raw_bytes=raw_bytes).raise_if_failed("E6 build_blob_record")

    with sqlite_dag_db:
        sqlite_dag_db.execute(
            """
            INSERT INTO blobs (
                content_sha256, storage_key, byte_size, content_type,
                body_omitted, is_truncated, head_excerpt
            ) VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            (
                blob_rec["content_sha256"],
                blob_rec["storage_key"],
                blob_rec["byte_size"],
                blob_rec["content_type"],
                1 if blob_rec["body_omitted"] else 0,
                1 if blob_rec["is_truncated"] else 0,
                blob_rec["head_excerpt"],
            ),
        )

    row = sqlite_dag_db.execute(
        "SELECT content_sha256, storage_key, byte_size, content_type, body_omitted, is_truncated, head_excerpt "
        "FROM blobs WHERE storage_key = ?",
        ("storage/blobs/e6_large.bin",),
    ).fetchone()
    assert row is not None
    reloaded = {
        "content_sha256": row["content_sha256"],
        "storage_key": row["storage_key"],
        "byte_size": row["byte_size"],
        "content_type": row["content_type"],
        "body_omitted": bool(row["body_omitted"]),
        "is_truncated": bool(row["is_truncated"]),
        "head_excerpt": row["head_excerpt"],
    }
    validate_blob_truncation_envelope(reloaded, raw_bytes=raw_bytes).raise_if_failed("E6 SQLite roundtrip")
    assert len(reloaded["head_excerpt"].encode("utf-8")) <= BLOB_HEAD_EXCERPT_BYTES
