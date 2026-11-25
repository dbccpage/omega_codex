"""Tier 2 boundary & adversarial E2E tests for F1: Node Identity, E9 & Claim Hygiene."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
from typing import Any

from jsonschema import Draft202012Validator
import pytest

from fixtures import make_valid_dag_v2_graph, poison_e9_stale_statement_sha
from harness import (
    DAG_V2_SCHEMA_VERSION,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    run_dag_v2_gate,
    validate_dag_node_v2,
    validate_graph_invariants,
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


def _materialize_base_store(ws: Path, repo_root: Path) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())

    lean_rel = "lean4/NodeCheck.lean"
    lean_bytes = b"theorem node_check_sound : True := trivial\n"
    (ws / lean_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / lean_rel).write_bytes(lean_bytes)
    lean_sha = compute_sha256_bytes(lean_bytes)
    _write_json(ws / "dag/v2/receipts/lean_node.json", {
        "verified": True,
        "source": lean_rel,
        "source_sha256": lean_sha,
        "direct_imports": {},
        "import_closure": {},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"node_check_sound": ["propext"]},
    })
    lean_loc = {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "NodeCheck",
        "file": lean_rel,
        "theorems": ["node_check_sound"],
        "receipt_path": "dag/v2/receipts/lean_node.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": lean_sha,
    }

    eid = make_edge_id("OWE-01", "supplies_terms", "DER-01")
    owe_stmt = "Host terms S0_host for finite carrier."
    der_stmt = "Derived result under S0_host on finite carrier."
    owe = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-01",
        "code": "O0.1",
        "title": "Host Node",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_host"],
        "defines_terms": ["S0_host"],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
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
        "title": "Derived Node",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_VERIFIED",
        "layer": "1_CORE",
        "holds_on": ["S0_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid],
        "artifacts": [lean_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(der_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-F1-01",
        "title": "Supply Host Terms",
        "rule_ids": ["RULE_01"],
        "terms_applied": ["S0_host"],
        "rationale": "Transfers S0_host to DER-01.",
        "countermodels_and_excluded_scope": ["Outside finite scope."],
        "witness_locators": [lean_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "OWE-01",
        "to_id": "DER-01",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_host"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Approved supply edge.",
    }
    _write_json(ws / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json", owe)
    _write_json(ws / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json", der)
    _write_json(ws / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)
    _write_json(ws / "dag/v2/indexes/terms_catalog.json", {"S0_host": "OWE-01"})
    _write_json(ws / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(ws / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "F1 Boundary Store",
        "description": "Synthetic store for F1 Tier 2 tests.",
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
            "supports": "F1 negative controls",
            "does_not_support": "Empirical claims",
            "narrowest_defensible_claim": "Schema invalidation checks",
            "next_test_needed": "Tier 3 integration",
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
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    })
    return owe, der, lean_loc


def test_e9_statement_edit_invalidates_statement_sha_and_taxonomy_review(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1/E9: Editing statement without updating SHA triggers STALE_STATEMENT_SHA256 & STALE_TAXONOMY_REVIEW."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    bad_graph = poison_e9_stale_statement_sha(graph)
    py_res = validate_graph_invariants(bad_graph, base_dir=isolated_workspace, verify_files=True)
    assert not py_res.ok
    assert "STALE_STATEMENT_SHA256" in py_res.codes()

    stale_rev_graph = copy.deepcopy(bad_graph)
    for node in stale_rev_graph["nodes"]:
        if node["id"] == "DER-52":
            node["statement_sha256"] = compute_sha256_text(node["statement"])
    rev_res = validate_graph_invariants(stale_rev_graph, base_dir=isolated_workspace, verify_files=True)
    assert "STALE_TAXONOMY_REVIEW_SHA" in rev_res.codes()

    _, der, _ = _materialize_base_store(isolated_workspace, repo_root)
    der_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json"
    der["statement"] = "Mutated claim text without refreshing statement_sha256."
    _write_json(der_path, der)

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    receipt = res.json()
    assert receipt["status"] == "BLOCKED"
    checks = {c["id"]: c for c in receipt["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is False
    assert any("statement_sha256 mismatch" in f for f in checks["SCHEMA_VALID"]["failures"])

    # Updating statement_sha256 without renewing taxonomy_review triggers STALE_TAXONOMY_REVIEW
    der["statement_sha256"] = compute_sha256_text(der["statement"])
    _write_json(der_path, der)
    res_tax = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_tax.returncode == 1
    checks_tax = {c["id"]: c for c in res_tax.json()["checks"]}
    assert checks_tax["TAXONOMY_REVIEW_CURRENT"]["passed"] is False
    assert any("STALE_TAXONOMY_REVIEW" in f for f in checks_tax["TAXONOMY_REVIEW_CURRENT"]["failures"])


@pytest.mark.parametrize(
    "bad_status",
    [
        pytest.param("BLOCKED", id="blocked"),
        pytest.param("OWED", id="owed"),
        pytest.param("QUARANTINED_UNVERIFIED", id="quarantined"),
        pytest.param("NEEDS_RE_REVIEW", id="needs-re-review"),
    ],
)
def test_derived_node_rejects_blocking_or_non_approved_gate_status(
    bad_status: str,
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1: DERIVED node with BLOCKED/OWED/QUARANTINED_UNVERIFIED/NEEDS_RE_REVIEW fails closed."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    bad_node = copy.deepcopy(graph["nodes"][1])
    bad_node["gate_status"] = bad_status
    py_res = validate_dag_node_v2(bad_node)
    assert not py_res.ok
    assert py_res.codes() & {"UNREVIEWED_DERIVED_NODE", "INVALID_DERIVED_GATE_STATUS"}

    _, der, _ = _materialize_base_store(isolated_workspace, repo_root)
    der["gate_status"] = bad_status
    _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json", der)
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["EDGE_DOCS_COMPLETE"]["passed"] is False


def test_owed_and_imagined_nodes_forbid_approved_gate_status(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1: OWED and IMAGINED nodes cannot claim gate_status='APPROVED'."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    bad_img = copy.deepcopy(graph["nodes"][3])
    bad_img["gate_status"] = "APPROVED"
    py_res = validate_dag_node_v2(bad_img)
    assert "INVALID_IMAGINED_GATE_STATUS" in py_res.codes()

    owe, _, _ = _materialize_base_store(isolated_workspace, repo_root)
    owe["gate_status"] = "APPROVED"
    _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json", owe)
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is False
    assert any("cannot claim gate_status APPROVED" in f for f in checks["SCHEMA_VALID"]["failures"])


def test_derived_node_forbids_non_empty_defines_terms_and_orphan_holds_on(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1: DERIVED node with defines_terms fails SCHEMA_VALID; unreferenced holds_on term fails TERMS_SUPPLIED."""
    _, der, _ = _materialize_base_store(isolated_workspace, repo_root)
    der["defines_terms"] = ["T_illegal_derived_term"]
    der["holds_on"] = ["S0_host", "T_orphan_unknown"]
    _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json", der)

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is False
    assert any("DERIVED nodes must not declare defines_terms" in f for f in checks["SCHEMA_VALID"]["failures"])
    assert checks["TERMS_SUPPLIED"]["passed"] is False
    assert any("unknown holds_on term 'T_orphan_unknown'" in f for f in checks["TERMS_SUPPLIED"]["failures"])


def test_strict_int_rejects_bool_revision_and_malformed_id_or_bucket(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1: Python bool revision=True, revision=0, malformed/blank id, blank title, and invalid bucket fail."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    base = graph["nodes"][2]

    schema = json.loads((repo_root / "dag/v2/schemas/dag_v2.schema.json").read_text(encoding="utf-8"))
    node_schema_val = Draft202012Validator({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/DagNodeV2",
    })

    bool_rev = copy.deepcopy(base)
    bool_rev["revision"] = True
    assert "INVALID_STRICT_INT" in validate_dag_node_v2(bool_rev).codes()

    zero_rev = copy.deepcopy(base)
    zero_rev["revision"] = 0
    assert not validate_dag_node_v2(zero_rev).ok

    bad_bucket = copy.deepcopy(base)
    bad_bucket["bucket"] = "SPECULATIVE"
    assert "SCHEMA_INVALID" in validate_dag_node_v2(bad_bucket).codes()

    blank_title = copy.deepcopy(base)
    blank_title["title"] = "   "
    assert "SCHEMA_INVALID" in validate_dag_node_v2(blank_title).codes()

    for bad_id in ("", "   ", 123):
        malformed_id = copy.deepcopy(base)
        malformed_id["id"] = bad_id
        assert "SCHEMA_INVALID" in validate_dag_node_v2(malformed_id).codes()
        assert list(node_schema_val.iter_errors(malformed_id))

    bad_pattern_id = copy.deepcopy(base)
    bad_pattern_id["id"] = "bad_id_no_hyphen"
    assert list(node_schema_val.iter_errors(bad_pattern_id))


def test_duplicate_node_id_rejected_in_python_and_rust(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1: Duplicate node ID fails validate_graph_invariants (DUPLICATE_NODE_ID) and quarantines dag_v2_gate."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    dup_graph = copy.deepcopy(graph)
    dup_node = copy.deepcopy(dup_graph["nodes"][1])
    dup_node["code"] = "D4.52-DUP"
    dup_graph["nodes"].append(dup_node)
    py_res = validate_graph_invariants(dup_graph, base_dir=isolated_workspace, verify_files=True)
    assert not py_res.ok
    assert "DUPLICATE_NODE_ID" in py_res.codes()

    _, der, _ = _materialize_base_store(isolated_workspace, repo_root)
    dup_shard = copy.deepcopy(der)
    dup_shard["code"] = "D1.1-DUP"
    _write_json(isolated_workspace / "dag/v2/nodes/ff/dup_der01.json", dup_shard)

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    receipt = res.json()
    assert receipt["status"] == "QUARANTINED"
    checks = {c["id"]: c for c in receipt["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is False
    assert any("Duplicate node id" in f for f in checks["SCHEMA_VALID"]["failures"])


def test_duplicate_node_codes_and_claim_hygiene_hype_words_rejected(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1: Duplicate node code and Claim Hygiene forbidden hype phrases ('proves') fail closed."""
    owe, der, _ = _materialize_base_store(isolated_workspace, repo_root)
    der["code"] = owe["code"]
    der["statement"] = "This finite derivation proves universal truth."
    der["statement_sha256"] = compute_sha256_text(der["statement"])
    der["taxonomy_review"]["reviewed_statement_sha256"] = der["statement_sha256"]
    _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json", der)

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is False
    failures = "\n".join(checks["SCHEMA_VALID"]["failures"])
    assert "Duplicate node code" in failures
    assert "Claim Hygiene forbidden term" in failures
