"""Tier 1 E2E tests for F4: Multi-Location Federated Artifact & Evidence Pointer Registry."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import time
from typing import Any

from jsonschema import Draft202012Validator
import pytest

from fixtures import make_all_9_locators, make_oversized_payload, make_valid_dag_v2_graph
from harness import (
    DAG_V2_SCHEMA_VERSION,
    LOCATOR_KINDS,
    CodexApiClient,
    build_blob_record,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    run_dag_v2_gate,
    upsert_dag_v2_sqlite,
    validate_blob_truncation_envelope,
    validate_dag_node_v2,
    validate_locator,
)

pytestmark = pytest.mark.tier1


def _shard_prefix(identifier: str) -> str:
    return hashlib.sha256(identifier.encode("utf-8")).hexdigest()[:2]


def _fs_stem(identifier: str) -> str:
    lowered = identifier.lower().replace("::", "__").replace(":", "__")
    cleaned = "".join(ch if (ch.isalnum() and ch.isascii()) or ch in "-_" else "_" for ch in lowered).strip("_") or "id"
    if len(cleaned) > 80:
        digest = hashlib.sha256(identifier.encode("utf-8")).hexdigest()[:12]
        cleaned = f"{cleaned[:64].rstrip('_')}_{digest}"
    return cleaned


def _canonical_doc_sha256(doc: dict[str, Any]) -> str:
    payload = {
        "doc_id": doc["doc_id"],
        "title": doc["title"],
        "rule_ids": doc["rule_ids"],
        "terms_applied": doc["terms_applied"],
        "rationale": doc["rationale"],
        "countermodels_and_excluded_scope": doc["countermodels_and_excluded_scope"],
        "witness_locators": doc["witness_locators"],
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")


def test_all_9_locator_kinds_pass_schema_and_file_hashes(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F4: All 9 ArtifactLocator union kinds validate against Python validator and JSON Schema."""
    locators = make_all_9_locators(isolated_workspace)
    assert {loc["kind"] for loc in locators} == set(LOCATOR_KINDS)

    schema = json.loads((repo_root / "dag/v2/schemas/dag_v2.schema.json").read_text(encoding="utf-8"))
    loc_val = Draft202012Validator({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/ArtifactLocator",
    })
    for loc in locators:
        validate_locator(loc, base_dir=isolated_workspace, verify_files=True).raise_if_failed(loc["kind"])
        errs = list(loc_val.iter_errors(loc))
        assert not errs, f"Schema errors for {loc['kind']}: {[e.message for e in errs]}"


def test_rust_gate_verifies_all_9_locator_kinds_including_multifile_lean(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F4: dag_v2_gate validates all 9 locator kinds, CAS blobs, and multi-file Lean import closure."""
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = isolated_workspace / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = isolated_workspace / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())

    # Multi-file Lean 4 closure: lean4/HelperMod.lean imported by lean4/MainMod.lean
    helper_rel = "lean4/HelperMod.lean"
    helper_bytes = b"def helperBit : Nat := 1\n"
    (isolated_workspace / helper_rel).parent.mkdir(parents=True, exist_ok=True)
    (isolated_workspace / helper_rel).write_bytes(helper_bytes)
    helper_sha = compute_sha256_bytes(helper_bytes)

    main_rel = "lean4/MainMod.lean"
    main_bytes = b"import HelperMod\ntheorem main_sound : helperBit = 1 := rfl\n"
    (isolated_workspace / main_rel).write_bytes(main_bytes)
    main_sha = compute_sha256_bytes(main_bytes)

    _write_json(isolated_workspace / "dag/v2/receipts/lean_main.json", {
        "verified": True,
        "source": main_rel,
        "source_sha256": main_sha,
        "direct_imports": {helper_rel: helper_sha},
        "import_closure": {helper_rel: helper_sha},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"main_sound": ["propext", "Quot.sound"]},
    })

    rust_rel = "code/rust/src/checks/checks_g03/src/loc_witness.rs"
    rust_bytes = b"#[test]\nfn test_locator_witness() { assert_eq!(2 + 2, 4); }\n"
    (isolated_workspace / rust_rel).parent.mkdir(parents=True, exist_ok=True)
    (isolated_workspace / rust_rel).write_bytes(rust_bytes)
    rust_sha = compute_sha256_bytes(rust_bytes)
    _write_json(isolated_workspace / "dag/v2/receipts/rust_loc.json", {
        "schema": "omega_codex.gated_execution_receipt/2",
        "exit_code": 0,
        "result": "PASS",
        "tests_run": 1,
        "failures": 0,
        "errors": 0,
        "skipped": 0,
        "bound_sha256": {rust_rel: rust_sha},
    })

    disk_rel = "dag/v2/evidence/note.md"
    disk_bytes = b"Line 1\nLine 2\nLine 3\n"
    (isolated_workspace / disk_rel).parent.mkdir(parents=True, exist_ok=True)
    (isolated_workspace / disk_rel).write_bytes(disk_bytes)

    cas_bytes = b"CAS-ARTIFACT-BYTES-V2"
    cas_sha = compute_sha256_bytes(cas_bytes)
    cas_file = isolated_workspace / f"dag/v2/cas/{cas_sha}"
    cas_file.parent.mkdir(parents=True, exist_ok=True)
    cas_file.write_bytes(cas_bytes)

    all_9 = [
        {
            "kind": "local_disk",
            "role": "doc_refs",
            "path": disk_rel,
            "line_start": 1,
            "line_end": 3,
            "content_sha256": compute_sha256_bytes(disk_bytes),
        },
        {
            "kind": "git_blob",
            "role": "doc_refs",
            "repo": "omega_codex",
            "commit_sha": "e742ac52d0a40000000000000000000000000001",
            "path": disk_rel,
            "git_blob_sha": "b" * 40,
        },
        {
            "kind": "lean_decl",
            "role": "lean_theorems",
            "module": "MainMod",
            "file": main_rel,
            "theorems": ["main_sound"],
            "receipt_path": "dag/v2/receipts/lean_main.json",
            "allowed_axioms": ["propext", "Quot.sound"],
            "source_sha256": main_sha,
        },
        {
            "kind": "rust_check",
            "role": "rust_checks",
            "crate": "checks_g03",
            "target": "loc_witness",
            "file": rust_rel,
            "receipt_path": "dag/v2/receipts/rust_loc.json",
        },
        {
            "kind": "vector_store",
            "role": "semantic_index",
            "provider": "openai",
            "store_id": "vs_001",
            "file_id": "file_001",
            "chunk_id": "chunk_001",
            "embedding_text_sha256": compute_sha256_text("federated locator vector"),
        },
        {
            "kind": "postgres_pgvector",
            "role": "memory_row",
            "dsn_alias": "supabase_primary",
            "schema": "omega_memory",
            "table": "claim_versions",
            "primary_key": "DER-90@rev-0001",
            "snapshot_revision": 1,
        },
        {
            "kind": "graph_db",
            "role": "topology_mirror",
            "engine": "neo4j",
            "node_uri": "neo4j://omega/nodes/DER-90",
        },
        {
            "kind": "object_storage",
            "role": "cas_bundle",
            "provider": "vercel_blob",
            "bucket": "omega-private",
            "storage_key": f"dag/v2/cas/{cas_sha}",
            "content_sha256": cas_sha,
            "byte_size": len(cas_bytes),
        },
        {
            "kind": "external_uri",
            "role": "reference_paper",
            "scheme": "zenodo",
            "uri": "https://zenodo.org/records/1234567",
            "identifier": "10.5281/zenodo.1234567",
            "cached_cas_sha256": cas_sha,
            "triage_disposition": "ADMITTED_REFERENCE",
        },
    ]

    eid = make_edge_id("OWE-01", "supplies_terms", "DER-90")
    owe_stmt = "Host terms S0_loc_host for multi-locator resolution."
    der_stmt = "Multi-locator node DER-90 resolved across 9 federated locator kinds."
    owe_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-01",
        "code": "O0.1",
        "title": "Locator Host",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_loc_host"],
        "defines_terms": ["S0_loc_host"],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"}],
        "outgoing_edge_ids": [eid],
        "incoming_edge_ids": [],
        "artifacts": [all_9[0]],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(owe_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    der_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-90",
        "code": "D4.90",
        "title": "Nine-Locator Node",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "holds_on": ["S0_loc_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid],
        "artifacts": all_9,
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(der_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-LOC-90",
        "title": "Federated Locator Evidence",
        "rule_ids": ["RULE_LOC_01"],
        "terms_applied": ["S0_loc_host"],
        "rationale": "Transfers host terms with multi-file Lean and Rust witnesses.",
        "countermodels_and_excluded_scope": ["Outside finite witness scope."],
        "witness_locators": [all_9[2], all_9[3]],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "OWE-01",
        "to_id": "DER-90",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_loc_host"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Federated locator edge.",
    }
    for n in (owe_node, der_node):
        _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix(n['id'])}/{_fs_stem(n['id'])}.json", n)
    _write_json(isolated_workspace / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)
    _write_json(isolated_workspace / "dag/v2/indexes/terms_catalog.json", {"S0_loc_host": "OWE-01"})
    _write_json(isolated_workspace / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(isolated_workspace / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "9-Locator Store",
        "description": "Tests all 9 ArtifactLocator variants.",
        "migrated_from_v1_sha256": "0" * 64,
        "snapshot_seq": 1,
        "sharding_spec": {
            "algorithm": "sha256_prefix",
            "prefix_hex_chars": 2,
            "max_stem_chars": 80,
            "colon_replacement": "__",
        },
        "buckets": {"DERIVED": "Derived", "OWED": "Owed", "IMAGINED": "Imagined"},
        "claim_hygiene_scope": {
            "supports": "9 federated locators",
            "does_not_support": "Network fetches",
            "narrowest_defensible_claim": "Local CAS and multi-file Lean resolution",
            "next_test_needed": "Tier 2 missing/mismatch E5",
        },
        "review_checkpoints": [],
        "subject_systems_ref": "dag/taxonomy/subject_systems.json",
        "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
        "source_graphs_ref": "indexes/source_graphs_tfqm.json",
        "terms_catalog_ref": "indexes/terms_catalog.json",
        "counts": {
            "nodes": 2,
            "edges": 1,
            "terms_docs": 0,
            "terms_catalog": 1,
            "lean_modules": 2,
            "lean_theorems": 1,
        },
    })

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("dag_v2_gate 9 locators")
    receipt = res.json()
    assert receipt["status"] == "PASS"
    checks = {c["id"]: c for c in receipt["checks"]}
    assert checks["LOCATOR_HASH_VALID"]["passed"] is True
    assert checks["LEAN_AXIOM_AND_RECEIPT_VALID"]["passed"] is True
    assert checks["RUST_RECEIPT_VALID"]["passed"] is True


def test_e6_oversized_blob_truncation_envelope_and_sqlite_storage(
    sqlite_dag_db: sqlite3.Connection,
) -> None:
    """F4/E6: >256 KB blob stores metadata + <=8 KB UTF-8 head_excerpt with body_omitted/is_truncated."""
    raw = make_oversized_payload()
    blob = build_blob_record("cas/oversized_sim.log", raw, content_type="text/plain")
    validate_blob_truncation_envelope(blob, raw_bytes=raw).raise_if_failed("E6 oversized blob")

    sqlite_dag_db.execute(
        """
        INSERT INTO blobs (content_sha256, storage_key, byte_size, content_type, body_omitted, is_truncated, head_excerpt)
        VALUES (?, ?, ?, ?, ?, ?, ?)
        """,
        (
            blob["content_sha256"],
            blob["storage_key"],
            blob["byte_size"],
            blob["content_type"],
            1 if blob["body_omitted"] else 0,
            1 if blob["is_truncated"] else 0,
            blob["head_excerpt"],
        ),
    )
    sqlite_dag_db.commit()
    row = sqlite_dag_db.execute(
        "SELECT * FROM blobs WHERE content_sha256 = ?", (blob["content_sha256"],)
    ).fetchone()
    assert row is not None
    assert row["body_omitted"] == 1
    assert row["is_truncated"] == 1
    assert len(row["head_excerpt"].encode("utf-8")) <= 8192


def test_e6_small_blob_under_256kb_not_truncated() -> None:
    """F4/E6: Payload <= 256 KB sets body_omitted=False, is_truncated=False, head_excerpt=None."""
    raw = b"Small deterministic witness payload.\n"
    blob = build_blob_record("cas/small.txt", raw, content_type="text/plain")
    validate_blob_truncation_envelope(blob, raw_bytes=raw).raise_if_failed("E6 small blob")
    assert blob["body_omitted"] is False
    assert blob["is_truncated"] is False
    assert blob["head_excerpt"] is None


def test_sqlite_artifact_locators_roundtrip_all_9_kinds(
    isolated_workspace: Path,
    sqlite_dag_db: sqlite3.Connection,
) -> None:
    """F4: SQLite artifact_locators table persists and roundtrips all 9 federated locator kinds."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    upsert_dag_v2_sqlite(sqlite_dag_db, graph, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)

    rows = sqlite_dag_db.execute(
        "SELECT kind, role, payload_json FROM artifact_locators WHERE owner_id = 'DER-52' ORDER BY locator_index ASC"
    ).fetchall()
    assert len(rows) == 9
    assert {row["kind"] for row in rows} == set(LOCATOR_KINDS)
    for row in rows:
        parsed = json.loads(row["payload_json"])
        validate_locator(parsed, base_dir=isolated_workspace, verify_files=True).raise_if_failed(row["kind"])


def test_m2_http_node_endpoint_exposes_federated_locators(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
) -> None:
    """F4 (M2): GET /api/v2/nodes/DER-52 returns DagNodeV2 with federated ArtifactLocator[] entries."""
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = isolated_workspace / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = isolated_workspace / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())

    graph = make_valid_dag_v2_graph(isolated_workspace)
    for node in graph["nodes"]:
        nid = node["id"]
        _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix(nid)}/{_fs_stem(nid)}.json", node)
    for edge in graph["edges"]:
        eid = edge["edge_id"]
        edge_payload = {"schema_version": DAG_V2_SCHEMA_VERSION, **edge}
        _write_json(isolated_workspace / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge_payload)
    _write_json(
        isolated_workspace / "dag/v2/indexes/terms_catalog.json",
        {
            "S0_lean_core_host": "OWE-01",
            "S4_retention_state_bit": "OWE-01",
        },
    )
    _write_json(isolated_workspace / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(isolated_workspace / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "F4 HTTP Store",
        "description": "Seeded store with DER-52 carrying all 9 ArtifactLocator kinds.",
        "migrated_from_v1_sha256": "0" * 64,
        "snapshot_seq": 1,
        "sharding_spec": {
            "algorithm": "sha256_prefix",
            "prefix_hex_chars": 2,
            "max_stem_chars": 80,
            "colon_replacement": "__",
        },
        "buckets": {"DERIVED": "Derived", "OWED": "Owed", "IMAGINED": "Imagined"},
        "claim_hygiene_scope": {
            "supports": "F4 HTTP endpoint locator retrieval",
            "does_not_support": "External network availability",
            "narrowest_defensible_claim": "Node endpoint returns federated ArtifactLocator[]",
            "next_test_needed": "Tier 2 missing/tampered checks",
        },
        "review_checkpoints": [],
        "subject_systems_ref": "dag/taxonomy/subject_systems.json",
        "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
        "source_graphs_ref": "indexes/source_graphs_tfqm.json",
        "terms_catalog_ref": "indexes/terms_catalog.json",
        "counts": {
            "nodes": len(graph["nodes"]),
            "edges": len(graph["edges"]),
            "terms_docs": 0,
            "terms_catalog": 2,
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    })

    preview_dir = isolated_workspace / "apps/codex_reader/web/public/preview"
    _write_json(preview_dir / "manifest.json", {
        "git_revision": "rev-0001",
        "node_count": len(graph["nodes"]),
        "open_obligation_count": 1,
    })
    _write_json(preview_dir / "claims.json", graph["nodes"])
    _write_json(preview_dir / "atlas_sections.json", [])
    dotenv_path = isolated_workspace / ".env"
    dotenv_path.write_text("", encoding="utf-8")

    proc = subprocess.Popen(
        [
            "py",
            "-3.12",
            "-m",
            "apps.codex_reader.chat_api.entrypoints.server",
            "--host",
            "127.0.0.1",
            "--port",
            str(free_tcp_port),
            "--preview-dir",
            str(preview_dir),
            "--dotenv",
            str(dotenv_path),
            "--v2-root",
            str(isolated_workspace / "dag/v2"),
        ],
        cwd=str(repo_root),
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
    )
    try:
        base_url = f"http://127.0.0.1:{free_tcp_port}"
        with CodexApiClient(base_url, timeout_s=5.0) as client:
            deadline = time.monotonic() + 10.0
            while time.monotonic() < deadline:
                rc = proc.poll()
                if rc is not None:
                    stderr_tail = proc.stderr.read().decode("utf-8", errors="replace")[-1000:] if proc.stderr else ""
                    raise AssertionError(
                        f"chat_api server exited early with code {rc} on {base_url}: {stderr_tail}"
                    )
                try:
                    if client.health().status_code == 200:
                        break
                except Exception:
                    time.sleep(0.1)
            else:
                raise AssertionError(f"chat_api server failed to become healthy on {base_url}")

            resp = client.get_node("DER-52")
            payload = client.require_json(resp, expected_status=200)
            node = payload["node"] if isinstance(payload.get("node"), dict) else payload
            validate_dag_node_v2(node).raise_if_failed("GET /api/v2/nodes/DER-52")
            assert {loc["kind"] for loc in node["artifacts"]} == set(LOCATOR_KINDS)
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5)
        if proc.stderr is not None:
            proc.stderr.close()
