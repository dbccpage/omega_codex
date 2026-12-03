"""Tier 2 adversarial & boundary E2E tests for F11: Multi-Store Sync (E6, E11, E12)."""

from __future__ import annotations

import json
from pathlib import Path
import sqlite3

import pytest

from harness import (
    BLOB_HEAD_EXCERPT_BYTES,
    BLOB_TRUNCATION_THRESHOLD_BYTES,
    build_blob_record,
    compute_sha256_bytes,
    inspect_sql_migrations,
    isolated_temp_postgres_db,
    probe_web_static,
    require_pg_dsn,
    run_python_module,
    validate_blob_truncation_envelope,
)

pytestmark = pytest.mark.tier2


def _assert_cli_subcommand_recognized(
    res: object,
    label: str,
    *,
    reject_traceback: bool = False,
) -> None:
    rc = getattr(res, "returncode")
    stderr = getattr(res, "stderr")
    for err_marker in ("ModuleNotFoundError", "ImportError", "SyntaxError"):
        assert err_marker not in stderr, (
            f"Pre-implementation guard: {label} failed with {err_marker} (rc={rc}): {stderr[:500]}"
        )
    if reject_traceback:
        assert "Traceback" not in stderr, (
            f"Pre-implementation guard: {label} failed with unhandled Traceback (rc={rc}): {stderr[:500]}"
        )
    assert rc != 2 and "invalid choice" not in stderr.lower(), (
        f"Pre-implementation guard: {label} rejected as unrecognized CLI/arg (rc={rc}): {stderr[:500]}"
    )


def _write_minimal_atlas_export_bundle(export_dir: Path, snapshot_revision: str, scope: str) -> None:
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
        "defines_terms": [],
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
        "declared_input_scope": scope,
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


def test_t2_f11_01_e11_vite_build_without_database_url_uses_lazy_getdb(
    repo_root: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Invariant (E11): web bundle builds and DB adapter defines lazy getDb() without top-level neon()/Proxy."""
    monkeypatch.delenv("DATABASE_URL", raising=False)
    web_dir = repo_root / "apps" / "codex_reader" / "web"
    static_info = probe_web_static(web_dir, require_dist=True)
    assert static_info["e11_top_level_db_leaks"] == [], (
        f"E11 top-level DATABASE_URL/neon leaks found: {static_info['e11_top_level_db_leaks']}"
    )

    ts_files = [
        p
        for p in (repo_root / "apps" / "codex_reader").rglob("*.ts*")
        if "node_modules" not in p.parts
    ]
    getdb_files = [
        p
        for p in ts_files
        if "function getDb" in p.read_text(encoding="utf-8", errors="replace")
        or "const getDb" in p.read_text(encoding="utf-8", errors="replace")
    ]
    assert getdb_files, "Expected explicit lazy getDb() helper in apps/codex_reader TypeScript sources (E11)"
    for path in getdb_files:
        text = path.read_text(encoding="utf-8", errors="replace")
        assert "new Proxy" not in text, f"E11 forbids Proxy wrapper around DB handle in {path}"


def test_t2_f11_02_e12_pg_verifier_defaults_non_destructive_and_aborts_on_existing_omega_memory(
    repo_root: Path,
    isolated_workspace: Path,
) -> None:
    """Invariant (E12): PG verifier defaults use_target_db_directly=False and aborts if omega_memory exists."""
    verifier = repo_root / "apps" / "codex_search" / "atlas" / "verify_postgres_schema_migration.py"
    assert verifier.is_file(), f"PR #572 migration verifier missing: {verifier}"

    verifier_src = verifier.read_text(encoding="utf-8")
    assert "use_target_db_directly" in verifier_src and "False" in verifier_src

    dsn = require_pg_dsn()
    with isolated_temp_postgres_db(dsn, use_target_db_directly=False) as temp_dsn:
        import psycopg

        omega_sql = (repo_root / "apps" / "codex_search" / "atlas" / "supabase_research_memory_schema.sql").read_text(
            encoding="utf-8"
        )
        with psycopg.connect(temp_dsn) as conn:
            conn.execute(omega_sql)
            conn.commit()

        with pytest.raises(RuntimeError, match="omega_memory"):
            with isolated_temp_postgres_db(temp_dsn, use_target_db_directly=True):
                pass

        res = run_python_module(
            "apps.codex_search.atlas.verify_postgres_schema_migration",
            ("--postgres-uri", temp_dsn, "--use-empty-target-db"),
            cwd=repo_root,
            workspace_root=isolated_workspace,
        )
        _assert_cli_subcommand_recognized(res, "verify_postgres_schema_migration --use-empty-target-db")
        assert res.returncode != 0, "E12: --use-empty-target-db must abort when omega_memory already exists"
        assert "omega_memory" in f"{res.stdout}\n{res.stderr}"


def test_t2_f11_03_e6_256kb_exact_vs_plus_one_and_multibyte_utf8_boundary() -> None:
    """Invariant (E6): 262144 bytes is not truncated; 262145 bytes + multibyte UTF-8 truncates to <=8192 bytes."""
    exact_payload = b"a" * BLOB_TRUNCATION_THRESHOLD_BYTES
    exact_rec = build_blob_record("storage/blobs/exact_256k.txt", exact_payload, content_type="text/plain")
    validate_blob_truncation_envelope(exact_rec, raw_bytes=exact_payload).raise_if_failed("E6 exact 256KB")
    assert exact_rec["body_omitted"] is False
    assert exact_rec["is_truncated"] is False
    assert exact_rec["head_excerpt"] is None

    plus_one_payload = b"a" * (BLOB_TRUNCATION_THRESHOLD_BYTES + 1)
    plus_one_rec = build_blob_record("storage/blobs/plus_one_256k.txt", plus_one_payload, content_type="text/plain")
    validate_blob_truncation_envelope(plus_one_rec, raw_bytes=plus_one_payload).raise_if_failed("E6 256KB+1")
    assert plus_one_rec["body_omitted"] is True
    assert plus_one_rec["is_truncated"] is True
    assert len(plus_one_rec["head_excerpt"].encode("utf-8")) <= BLOB_HEAD_EXCERPT_BYTES

    # Multibyte 4-byte UTF-8 sequence straddling byte 8192 boundary
    prefix = ("x" * (BLOB_HEAD_EXCERPT_BYTES - 2)).encode("utf-8")
    emoji_chunk = "🚀".encode("utf-8") * 500
    tail = b"z" * (BLOB_TRUNCATION_THRESHOLD_BYTES + 1024 - len(prefix) - len(emoji_chunk))
    utf8_payload = prefix + emoji_chunk + tail
    utf8_rec = build_blob_record("storage/blobs/utf8_boundary.txt", utf8_payload, content_type="text/plain")
    validate_blob_truncation_envelope(utf8_rec, raw_bytes=utf8_payload).raise_if_failed("E6 multibyte boundary")
    excerpt = utf8_rec["head_excerpt"]
    assert isinstance(excerpt, str) and "\ufffd" not in excerpt
    assert len(excerpt.encode("utf-8")) <= BLOB_HEAD_EXCERPT_BYTES


def test_t2_f11_04_rls_denies_anon_writes_across_omega_memory_and_codex_reader(
    repo_root: Path,
) -> None:
    """Invariant: RLS and REVOKE policies forbid anon writes across omega_memory and codex_reader."""
    reader_sql = sorted((repo_root / "apps" / "codex_reader" / "sql" / "migrations").glob("*.sql"))
    omega_sql = repo_root / "apps" / "codex_search" / "atlas" / "supabase_research_memory_schema.sql"
    report = inspect_sql_migrations([*reader_sql, omega_sql])
    assert report["has_enable_rls"] is True
    assert report["has_security_invoker"] is True
    assert report["has_search_path_empty"] is True
    assert report["has_edge_transitions"] is True
    assert report["has_edge_terms_docs"] is True

    combined = "\n".join(p.read_text(encoding="utf-8") for p in (*reader_sql, omega_sql)).lower()
    assert "revoke all" in combined and "anon" in combined

    dsn = require_pg_dsn()
    with isolated_temp_postgres_db(dsn, use_target_db_directly=False) as temp_dsn:
        import psycopg

        with psycopg.connect(temp_dsn) as conn:
            conn.execute(omega_sql.read_text(encoding="utf-8"))
            for sql_path in reader_sql:
                conn.execute(sql_path.read_text(encoding="utf-8"))
            conn.execute("DO $$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'anon') THEN CREATE ROLE anon; END IF; END $$;")
            conn.commit()
            with pytest.raises(psycopg.errors.InsufficientPrivilege, match="permission denied"):
                conn.execute("SET LOCAL ROLE anon")
                conn.execute(
                    "INSERT INTO omega_memory.snapshots (snapshot_revision, is_published) VALUES ('rev-anon', FALSE)"
                )


def test_t2_f11_05_vercel_blob_and_upstash_redis_missing_env_fail_closed(
    repo_root: Path,
    isolated_workspace: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Invariant: Vercel Blob and Upstash Redis adapters fail closed when required env secrets are unset."""
    monkeypatch.delenv("BLOB_READ_WRITE_TOKEN", raising=False)
    monkeypatch.delenv("UPSTASH_REDIS_REST_URL", raising=False)
    monkeypatch.delenv("UPSTASH_REDIS_REST_TOKEN", raising=False)

    search_roots = [repo_root / "apps" / "codex_reader", repo_root / "apps" / "codex_search"]
    py_adapters = [
        p
        for root in search_roots
        for p in root.rglob("*.py")
        if ("vercel" in p.name.lower() or "upstash" in p.name.lower() or "redis" in p.name.lower())
        and "__pycache__" not in p.parts
    ]
    assert py_adapters, (
        "Missing Python Vercel Blob / Upstash Redis storage adapter module under apps/codex_reader or apps/codex_search"
    )

    for adapter_path in py_adapters:
        rel_mod = adapter_path.relative_to(repo_root).with_suffix("").as_posix().replace("/", ".")
        res = run_python_module(
            rel_mod,
            ("--self-check",),
            cwd=repo_root,
            workspace_root=isolated_workspace,
            env_overrides={
                "BLOB_READ_WRITE_TOKEN": "",
                "UPSTASH_REDIS_REST_URL": "",
                "UPSTASH_REDIS_REST_TOKEN": "",
            },
        )
        _assert_cli_subcommand_recognized(res, rel_mod, reject_traceback=True)
        assert res.returncode != 0, f"{rel_mod} must fail closed when required tokens are unset"
        diag = f"{res.stdout}\n{res.stderr}"
        diag_upper = diag.upper()
        assert (
            "BLOB_READ_WRITE_TOKEN" in diag
            or "UPSTASH_REDIS" in diag_upper
            or "MISSING_ENV" in diag_upper
            or "MISSING_CREDENTIAL" in diag_upper
        ), (
            f"{rel_mod} --self-check failure must name missing env credential/config "
            f"(BLOB_READ_WRITE_TOKEN / UPSTASH_REDIS / MISSING_ENV), got: {diag[:500]}"
        )


def test_t2_f11_06_corrupt_snapshot_rejected_atomically_by_build_db(
    repo_root: Path,
    isolated_workspace: Path,
    tmp_path: Path,
) -> None:
    """Invariant: corrupt export_summary.json SHA-256 is rejected atomically by build-db without clobbering prior DB."""
    db_path = tmp_path / "atomic_memory.sqlite3"
    valid_export = tmp_path / "valid_export"
    corrupt_export = tmp_path / "corrupt_export"
    valid_rev = "1" * 40
    corrupt_rev = "2" * 40

    _write_minimal_atlas_export_bundle(valid_export, valid_rev, "valid_scope")
    run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "build-db", "--export-dir", str(valid_export)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F11 initial valid build-db")

    _write_minimal_atlas_export_bundle(corrupt_export, corrupt_rev, "corrupt_scope")
    summary_file = corrupt_export / "export_summary.json"
    summary_data = json.loads(summary_file.read_text(encoding="utf-8"))
    summary_data["result_cards_jsonl_sha256"] = "0" * 64
    summary_file.write_text(json.dumps(summary_data, indent=2), encoding="utf-8")

    corrupt_res = run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(db_path), "build-db", "--export-dir", str(corrupt_export)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(corrupt_res, "apps.codex_search.atlas memory build-db")
    assert corrupt_res.returncode != 0, "Corrupt export_summary.json SHA-256 must fail build-db"

    conn = sqlite3.connect(str(db_path))
    try:
        snaps = [row[0] for row in conn.execute("SELECT snapshot_revision FROM snapshots").fetchall()]
    finally:
        conn.close()
    assert valid_rev in snaps, "Prior valid snapshot must remain intact after failed build-db"
    assert corrupt_rev not in snaps, "Corrupt snapshot must not be committed"
