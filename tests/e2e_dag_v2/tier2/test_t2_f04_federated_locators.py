"""Tier 2 boundary & adversarial E2E tests for F4: Federated Locators (E5, E6)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from jsonschema import Draft202012Validator
import pytest

from fixtures import (
    make_all_9_locators,
    make_oversized_payload,
    make_valid_dag_v2_graph,
    poison_e5_missing_or_stale_locator,
)
from harness import (
    BLOB_HEAD_EXCERPT_BYTES,
    DAG_V2_SCHEMA_VERSION,
    LOCATOR_KINDS,
    build_blob_record,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    run_dag_v2_gate,
    validate_blob_truncation_envelope,
    validate_graph_invariants,
    validate_locator,
)

pytestmark = pytest.mark.tier2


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


def _materialize_locator_store(
    ws: Path,
    repo_root: Path,
    *,
    disk_path_override: str | None = None,
    line_start: int = 1,
    line_end: int = 2,
    omit_lean_import_closure: bool = False,
    rust_skipped: int = 0,
    external_triage: str = "ADMITTED_REFERENCE",
    external_uri_override: str | None = None,
    delete_disk_file: bool = False,
    tamper_disk_file: bool = False,
    tamper_cas_blob: bool = False,
) -> None:
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())

    helper_rel = "lean4/LocHelper.lean"
    helper_bytes = b"def locHelper : Nat := 1\n"
    (ws / helper_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / helper_rel).write_bytes(helper_bytes)
    helper_sha = compute_sha256_bytes(helper_bytes)

    main_rel = "lean4/LocMain.lean"
    main_bytes = b"import LocHelper\ntheorem loc_sound : locHelper = 1 := rfl\n"
    (ws / main_rel).write_bytes(main_bytes)
    main_sha = compute_sha256_bytes(main_bytes)

    _write_json(ws / "dag/v2/receipts/lean_loc_main.json", {
        "verified": True,
        "source": main_rel,
        "source_sha256": main_sha,
        "direct_imports": {} if omit_lean_import_closure else {helper_rel: helper_sha},
        "import_closure": {} if omit_lean_import_closure else {helper_rel: helper_sha},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"loc_sound": ["propext"]},
    })
    lean_loc = {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "LocMain",
        "file": main_rel,
        "theorems": ["loc_sound"],
        "receipt_path": "dag/v2/receipts/lean_loc_main.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": main_sha,
    }

    rust_rel = "code/rust/src/checks/checks_g03/src/loc_neg.rs"
    rust_bytes = b"#[test]\nfn loc_neg() { assert_eq!(1, 1); }\n"
    (ws / rust_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / rust_rel).write_bytes(rust_bytes)
    rust_sha = compute_sha256_bytes(rust_bytes)
    _write_json(ws / "dag/v2/receipts/rust_loc_neg.json", {
        "schema": "omega_codex.gated_execution_receipt/2",
        "exit_code": 0,
        "result": "PASS",
        "tests_run": 1,
        "failures": 0,
        "errors": 0,
        "skipped": rust_skipped,
        "bound_sha256": {rust_rel: rust_sha},
    })
    rust_loc = {
        "kind": "rust_check",
        "role": "rust_checks",
        "crate": "checks_g03",
        "target": "loc_neg",
        "file": rust_rel,
        "receipt_path": "dag/v2/receipts/rust_loc_neg.json",
    }

    disk_rel = "dag/v2/evidence/loc_note.md"
    disk_bytes = b"Line 1\nLine 2\n"
    disk_sha = compute_sha256_bytes(disk_bytes)
    if not delete_disk_file:
        (ws / disk_rel).parent.mkdir(parents=True, exist_ok=True)
        (ws / disk_rel).write_bytes(b"TAMPERED-DISK-BYTES\n" if tamper_disk_file else disk_bytes)

    cas_bytes = b"CAS-E5-OBJECT"
    cas_sha = compute_sha256_bytes(cas_bytes)
    cas_file = ws / f"dag/v2/cas/{cas_sha}"
    cas_file.parent.mkdir(parents=True, exist_ok=True)
    cas_file.write_bytes(b"TAMPERED-CAS" if tamper_cas_blob else cas_bytes)

    disk_loc = {
        "kind": "local_disk",
        "role": "doc_refs",
        "path": disk_path_override or disk_rel,
        "line_start": line_start,
        "line_end": line_end,
        "content_sha256": disk_sha,
    }
    ext_loc = {
        "kind": "external_uri",
        "role": "reference_paper",
        "scheme": "zenodo",
        "uri": external_uri_override if external_uri_override is not None else "https://zenodo.org/records/9999999",
        "identifier": "10.5281/zenodo.9999999",
        "cached_cas_sha256": cas_sha,
        "triage_disposition": external_triage,
    }
    vec_loc = {
        "kind": "vector_store",
        "role": "semantic_index",
        "provider": "openai",
        "store_id": "vs_neg",
        "file_id": "file_neg",
    }

    eid = make_edge_id("OWE-01", "supplies_terms", "DER-01")
    owe_stmt = "Host terms S0_loc_neg."
    der_stmt = "Derived locator claim under S0_loc_neg."
    owe = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-01",
        "code": "O0.1",
        "title": "Locator Neg Host",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_loc_neg"],
        "defines_terms": ["S0_loc_neg"],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"}],
        "outgoing_edge_ids": [eid],
        "incoming_edge_ids": [],
        "artifacts": [lean_loc],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(owe_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    der = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-01",
        "code": "D1.1",
        "title": "Locator Neg Derived",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "1_CORE",
        "holds_on": ["S0_loc_neg"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid],
        "artifacts": [disk_loc, lean_loc, rust_loc, ext_loc, vec_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(der_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-LOC-NEG-01",
        "title": "Locator Negative Evidence",
        "rule_ids": ["RULE_01"],
        "terms_applied": ["S0_loc_neg"],
        "rationale": "Transfers S0_loc_neg.",
        "countermodels_and_excluded_scope": ["Outside finite scope."],
        "witness_locators": [lean_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "OWE-01",
        "to_id": "DER-01",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_loc_neg"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Locator supply edge.",
    }
    for n in (owe, der):
        _write_json(ws / f"dag/v2/nodes/{_shard_prefix(n['id'])}/{_fs_stem(n['id'])}.json", n)
    _write_json(ws / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)
    _write_json(ws / "dag/v2/indexes/terms_catalog.json", {"S0_loc_neg": "OWE-01"})
    _write_json(ws / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(ws / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "F4 Negative Store",
        "description": "Negative locator tests.",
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
            "supports": "F4 negative tests",
            "does_not_support": "Empirical claims",
            "narrowest_defensible_claim": "Locator failure modes",
            "next_test_needed": "None",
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


def test_e5_missing_local_disk_file_blocks_derived_while_sibling_locators_readable(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F4/E5: Missing local_disk file triggers LOCATOR_MISSING_FILE & blocks DERIVED while siblings stay valid."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    bad = poison_e5_missing_or_stale_locator(graph, isolated_workspace, mode="missing")
    py_res = validate_graph_invariants(bad, base_dir=isolated_workspace, verify_files=True)
    assert "LOCATOR_MISSING_FILE" in py_res.codes()

    _materialize_locator_store(isolated_workspace, repo_root, delete_disk_file=True)
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["LOCATOR_HASH_VALID"]["passed"] is False
    assert any("missing local_disk file" in f for f in checks["LOCATOR_HASH_VALID"]["failures"])
    assert checks["LEAN_AXIOM_AND_RECEIPT_VALID"]["passed"] is True
    assert checks["RUST_RECEIPT_VALID"]["passed"] is True


def test_e5_tampered_file_and_cas_hash_mismatch_rejected(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F4/E5: Tampered local_disk or CAS blob file triggers LOCATOR_HASH_MISMATCH / SHA-256 mismatch."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    bad = poison_e5_missing_or_stale_locator(graph, isolated_workspace, mode="hash_mismatch")
    assert "LOCATOR_HASH_MISMATCH" in validate_graph_invariants(bad, base_dir=isolated_workspace, verify_files=True).codes()

    _materialize_locator_store(isolated_workspace, repo_root, tamper_disk_file=True, tamper_cas_blob=True)
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    failures = "\n".join(checks["LOCATOR_HASH_VALID"]["failures"])
    assert "SHA-256 mismatch" in failures
    assert "CAS blob digest mismatch" in failures


def test_external_uri_quarantined_and_invalid_scheme_rejected(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F4: Invalid external_uri scheme, missing uri/identifier, tampered CAS, and QUARANTINED block promotion."""
    locs = make_all_9_locators(isolated_workspace)
    bad_ext = dict(locs[8])
    bad_ext["scheme"] = "ftp_untrusted"
    assert "INVALID_EXTERNAL_SCHEME" in validate_locator(bad_ext).codes()

    for missing_field in ("uri", "identifier"):
        no_field = dict(locs[8])
        no_field.pop(missing_field)
        assert "MISSING_LOCATOR_FIELD" in validate_locator(no_field).codes()

    _materialize_locator_store(isolated_workspace, repo_root, external_triage="QUARANTINED")
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["LOCATOR_HASH_VALID"]["passed"] is False
    assert any("QUARANTINED" in f for f in checks["LOCATOR_HASH_VALID"]["failures"])

    _materialize_locator_store(isolated_workspace, repo_root, external_uri_override="   ")
    res_empty_uri = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_empty_uri.returncode == 1
    checks_uri = {c["id"]: c for c in res_empty_uri.json()["checks"]}
    assert checks_uri["LOCATOR_HASH_VALID"]["passed"] is False
    assert any("external_uri empty uri or identifier" in f for f in checks_uri["LOCATOR_HASH_VALID"]["failures"])

    _materialize_locator_store(isolated_workspace, repo_root, tamper_cas_blob=True)
    res_cas = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_cas.returncode == 1
    checks_cas = {c["id"]: c for c in res_cas.json()["checks"]}
    assert checks_cas["LOCATOR_HASH_VALID"]["passed"] is False
    assert any("external_uri CAS blob digest mismatch" in f for f in checks_cas["LOCATOR_HASH_VALID"]["failures"])


_REQUIRED_BY_LOCATOR_KIND: dict[str, tuple[str, ...]] = {
    "local_disk": ("role", "path"),
    "git_blob": ("role", "repo", "commit_sha", "path"),
    "lean_decl": ("role", "module", "file", "theorems"),
    "rust_check": ("role", "crate", "target"),
    "vector_store": ("role", "provider", "store_id", "file_id"),
    "postgres_pgvector": ("role", "dsn_alias", "schema", "table", "primary_key"),
    "graph_db": ("role", "engine", "node_uri"),
    "object_storage": ("role", "provider", "bucket", "storage_key", "content_sha256"),
    "external_uri": ("role", "scheme", "uri", "identifier"),
}


@pytest.mark.parametrize("locator_kind", sorted(LOCATOR_KINDS))
def test_missing_union_required_fields_rejected_across_all_9_locator_kinds(
    locator_kind: str,
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F4: Dropping any union-required field fails validate_locator and dag_v2.schema.json $defs.ArtifactLocator."""
    schema = json.loads((repo_root / "dag/v2/schemas/dag_v2.schema.json").read_text(encoding="utf-8"))
    loc_schema_val = Draft202012Validator({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/ArtifactLocator",
    })
    by_kind = {loc["kind"]: loc for loc in make_all_9_locators(isolated_workspace)}
    base = by_kind[locator_kind]
    for req_field in _REQUIRED_BY_LOCATOR_KIND[locator_kind]:
        bad_loc = dict(base)
        bad_loc.pop(req_field)
        py_res = validate_locator(bad_loc)
        assert not py_res.ok, f"{locator_kind} missing {req_field} unexpectedly passed validate_locator"
        assert list(loc_schema_val.iter_errors(bad_loc)), (
            f"{locator_kind} missing {req_field} unexpectedly passed $defs.ArtifactLocator"
        )


def test_e6_oversized_blob_metadata_and_head_excerpt_bounds_rejected() -> None:
    """F4/E6: >256 KB blob must omit body, mark truncated, cap excerpt at <=8 KB, and match SHA-256."""
    raw = make_oversized_payload()
    valid_blob = build_blob_record("cas/big.bin", raw)

    untruncated = dict(valid_blob, body_omitted=False, is_truncated=False)
    assert {"E6_BODY_NOT_OMITTED", "E6_NOT_MARKED_TRUNCATED"} <= validate_blob_truncation_envelope(
        untruncated, raw_bytes=raw
    ).codes()

    oversized_excerpt = dict(valid_blob, head_excerpt="x" * (BLOB_HEAD_EXCERPT_BYTES + 10))
    assert "E6_EXCERPT_BOUNDS" in validate_blob_truncation_envelope(oversized_excerpt, raw_bytes=raw).codes()

    bad_sha = dict(valid_blob, content_sha256="0" * 64)
    assert "BLOB_HASH_MISMATCH" in validate_blob_truncation_envelope(bad_sha, raw_bytes=raw).codes()


def test_malformed_locator_missing_fields_invalid_line_span_and_unsafe_traversal(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F4: Missing union fields, invalid line spans, and traversal paths fail closed."""
    assert "UNKNOWN_LOCATOR_KIND" in validate_locator({"kind": "s3_unknown", "role": "x"}).codes()
    assert "MISSING_LOCATOR_FIELD" in validate_locator({"kind": "postgres_pgvector", "role": "memory_row"}).codes()
    assert "INVALID_LINE_SPAN" in validate_locator({
        "kind": "local_disk",
        "role": "doc_refs",
        "path": "a.md",
        "line_start": 5,
        "line_end": 2,
    }).codes()

    # Out-of-bounds line_end > file lines in dag_v2_gate
    _materialize_locator_store(isolated_workspace, repo_root, line_start=1, line_end=999)
    res_span = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_span.returncode == 1
    checks_span = {c["id"]: c for c in res_span.json()["checks"]}
    assert any("exceeds" in f for f in checks_span["LOCATOR_HASH_VALID"]["failures"])

    # Unsafe traversal path
    _materialize_locator_store(isolated_workspace, repo_root, disk_path_override="../outside.txt")
    res_trav = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_trav.returncode == 1
    checks_trav = {c["id"]: c for c in res_trav.json()["checks"]}
    assert any("unsafe local_disk path" in f for f in checks_trav["LOCATOR_HASH_VALID"]["failures"])


def test_lean_missing_import_closure_and_rust_skipped_receipt_blocked(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F4: Omitted Lean transitive import and Rust receipt with skipped=1 both fail strict gate."""
    _materialize_locator_store(
        isolated_workspace,
        repo_root,
        omit_lean_import_closure=True,
        rust_skipped=1,
    )
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["LEAN_AXIOM_AND_RECEIPT_VALID"]["passed"] is False
    assert any("import_closure omits transitive import" in f for f in checks["LEAN_AXIOM_AND_RECEIPT_VALID"]["failures"])
    assert checks["RUST_RECEIPT_VALID"]["passed"] is False
    assert any("did not cleanly PASS without skips" in f for f in checks["RUST_RECEIPT_VALID"]["failures"])
