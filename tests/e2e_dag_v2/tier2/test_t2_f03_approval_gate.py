"""Tier 2 boundary & adversarial E2E tests for F3: Approval Gate, Lean/Rust Receipts & Firewall."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import subprocess
import time
from typing import Any

import pytest

from fixtures import (
    make_valid_dag_v2_graph,
    make_valid_gate_receipt,
    poison_e9_stale_statement_sha,
    poison_gate_receipt_classical_choice,
    poison_gate_receipt_missing_check,
    poison_gate_receipt_sorry,
    poison_gate_receipt_with_failed_check,
)
from harness import (
    DAG_V2_SCHEMA_VERSION,
    CodexApiClient,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    run_dag_v2_gate,
    validate_gate_receipt,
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


def _materialize_gate_store(
    ws: Path,
    repo_root: Path,
    *,
    lean_axioms: list[str] | None = None,
    rust_schema: str = "omega_codex.gated_execution_receipt/2",
    rust_bound_mismatch: bool = False,
    rust_omit_receipt_path: bool = False,
    omit_der_locators: bool = False,
    imagined_feeds_derived: bool = False,
) -> tuple[dict[str, Any], dict[str, Any]]:
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())

    lean_rel = "lean4/GateNeg.lean"
    lean_bytes = b"theorem gate_neg_sound : True := trivial\n"
    (ws / lean_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / lean_rel).write_bytes(lean_bytes)
    lean_sha = compute_sha256_bytes(lean_bytes)
    _write_json(ws / "dag/v2/receipts/lean_gate_neg.json", {
        "verified": True,
        "source": lean_rel,
        "source_sha256": lean_sha,
        "direct_imports": {},
        "import_closure": {},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"gate_neg_sound": lean_axioms if lean_axioms is not None else ["propext"]},
    })
    lean_loc = {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "GateNeg",
        "file": lean_rel,
        "theorems": ["gate_neg_sound"],
        "receipt_path": "dag/v2/receipts/lean_gate_neg.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": lean_sha,
    }

    rust_rel = "code/rust/src/checks/checks_g03/src/gate_neg.rs"
    rust_bytes = b"#[test]\nfn gate_neg() { assert_eq!(1, 1); }\n"
    (ws / rust_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / rust_rel).write_bytes(rust_bytes)
    rust_sha = ("0" * 64) if rust_bound_mismatch else compute_sha256_bytes(rust_bytes)
    _write_json(ws / "dag/v2/receipts/rust_gate_neg.json", {
        "schema": rust_schema,
        "exit_code": 0,
        "result": "PASS",
        "tests_run": 1,
        "failures": 0,
        "errors": 0,
        "skipped": 0,
        "bound_sha256": {rust_rel: rust_sha},
    })
    rust_loc: dict[str, Any] = {
        "kind": "rust_check",
        "role": "rust_checks",
        "crate": "checks_g03",
        "target": "gate_neg",
        "file": rust_rel,
    }
    if not rust_omit_receipt_path:
        rust_loc["receipt_path"] = "dag/v2/receipts/rust_gate_neg.json"

    eid = make_edge_id("OWE-01", "supplies_terms", "DER-01")
    owe_stmt = "Host terms S0_neg_host."
    der_stmt = "Derived result under S0_neg_host."
    owe = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-01",
        "code": "O0.1",
        "title": "Negative Gate Host",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "IMAGINED" if imagined_feeds_derived else "OWED",
        "status_detail": "PLANNED_STAGE" if imagined_feeds_derived else "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_neg_host"],
        "defines_terms": ["S0_neg_host"],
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
        "title": "Negative Gate Derived",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "1_CORE",
        "holds_on": ["S0_neg_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid],
        "artifacts": [] if omit_der_locators else [lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(der_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-GATE-NEG-01",
        "title": "Gate Negative Evidence",
        "rule_ids": ["RULE_01"],
        "terms_applied": ["S0_neg_host"],
        "rationale": "Transfers S0_neg_host.",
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
        "terms_applied": ["S0_neg_host"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Supply edge.",
    }
    for n in (owe, der):
        _write_json(ws / f"dag/v2/nodes/{_shard_prefix(n['id'])}/{_fs_stem(n['id'])}.json", n)
    _write_json(ws / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)
    _write_json(ws / "dag/v2/indexes/terms_catalog.json", {"S0_neg_host": "OWE-01"})
    _write_json(ws / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(ws / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "F3 Negative Store",
        "description": "Negative gate verification store.",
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
            "supports": "F3 negative tests",
            "does_not_support": "External claims",
            "narrowest_defensible_claim": "Fail-closed gate enforcement",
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
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    })
    return lean_loc, rust_loc


@pytest.mark.parametrize(
    "forbidden_axiom",
    [
        pytest.param("Classical.choice", id="classical-choice"),
        pytest.param("sorryAx", id="sorry-ax"),
    ],
)
def test_undeclared_classical_choice_and_sorry_blocked_in_python_and_rust(
    forbidden_axiom: str,
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F3: Lean Classical.choice or sorry/sorryAx fails both Python GateReceipt and Rust dag_v2_gate."""
    base = make_valid_gate_receipt("DER-52")
    assert "FORBIDDEN_LEAN_AXIOM" in validate_gate_receipt(poison_gate_receipt_classical_choice(base)).codes()
    assert "LEAN_SORRY_FORBIDDEN" in validate_gate_receipt(poison_gate_receipt_sorry(base)).codes()

    undeclared = copy.deepcopy(base)
    undeclared["lean_verification"]["allowed_axioms"] = ["propext"]
    undeclared["lean_verification"]["used_axioms"] = ["propext", "Quot.sound"]
    assert "DISALLOWED_LEAN_AXIOM" in validate_gate_receipt(undeclared).codes()

    _materialize_gate_store(isolated_workspace, repo_root, lean_axioms=["propext", forbidden_axiom])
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
    assert checks["LEAN_AXIOM_AND_RECEIPT_VALID"]["passed"] is False


def test_missing_rust_receipt_python_v1_receipt_and_bound_sha_mismatch_blocked(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F3: Missing receipt_path, Python /1 receipt, bound_sha256 mismatch, and missing locators block strict gate."""
    # Missing receipt_path on rust_check -> MISSING_RUST_RECEIPT on RUST_RECEIPT_VALID
    _materialize_gate_store(isolated_workspace, repo_root, rust_omit_receipt_path=True)
    res_missing = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_missing.returncode == 1
    assert res_missing.json()["status"] == "BLOCKED"
    checks_missing = {c["id"]: c for c in res_missing.json()["checks"]}
    assert checks_missing["RUST_RECEIPT_VALID"]["passed"] is False
    assert any("MISSING_RUST_RECEIPT" in f for f in checks_missing["RUST_RECEIPT_VALID"]["failures"])

    # Python v1 receipt + bound_sha256 mismatch
    _materialize_gate_store(
        isolated_workspace,
        repo_root,
        rust_schema="omega_codex.gated_execution_receipt/1",
    )
    res_v1 = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_v1.returncode == 1
    checks_v1 = {c["id"]: c for c in res_v1.json()["checks"]}
    assert checks_v1["RUST_RECEIPT_VALID"]["passed"] is False
    assert any("GATED_RECEIPT_RECORDED_UNDER_PYTHON" in f for f in checks_v1["RUST_RECEIPT_VALID"]["failures"])

    _materialize_gate_store(isolated_workspace, repo_root, rust_bound_mismatch=True)
    res_sha = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_sha.returncode == 1
    checks_sha = {c["id"]: c for c in res_sha.json()["checks"]}
    assert checks_sha["RUST_RECEIPT_VALID"]["passed"] is False
    assert any("STALE_RUST_RECEIPT" in f for f in checks_sha["RUST_RECEIPT_VALID"]["failures"])

    _materialize_gate_store(isolated_workspace, repo_root, omit_der_locators=True)
    res_no_loc = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_no_loc.returncode == 1
    checks_nl = {c["id"]: c for c in res_no_loc.json()["checks"]}
    assert checks_nl["LEAN_AXIOM_AND_RECEIPT_VALID"]["passed"] is False


def test_stale_statement_sha_and_owed_to_derived_blocked(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F3: OPEN_PROOF_OBLIGATION OWED node feeding DERIVED and stale statement_sha256 are blocked."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    bad_owed = copy.deepcopy(graph)
    bad_owed["nodes"][0]["status_detail"] = "OPEN_PROOF_OBLIGATION"
    res = validate_graph_invariants(bad_owed, base_dir=isolated_workspace, verify_files=True)
    assert not res.ok
    assert "UNAPPROVED_UPSTREAM_NODE" in res.codes()

    bad_derives = copy.deepcopy(graph)
    old_eid = bad_derives["edges"][0]["edge_id"]
    new_eid = make_edge_id("OWE-01", "derives", "DER-52")
    bad_derives["edges"][0]["kind"] = "derives"
    bad_derives["edges"][0]["edge_id"] = new_eid
    bad_derives["nodes"][0]["outgoing_edge_ids"] = [new_eid]
    bad_derives["nodes"][1]["incoming_edge_ids"] = [
        new_eid if eid == old_eid else eid for eid in bad_derives["nodes"][1]["incoming_edge_ids"]
    ]
    res_derives = validate_graph_invariants(bad_derives, base_dir=isolated_workspace, verify_files=True)
    assert not res_derives.ok
    assert "UNAPPROVED_UPSTREAM_NODE" in res_derives.codes()

    stale_graph = poison_e9_stale_statement_sha(graph)
    stale_res = validate_graph_invariants(stale_graph, base_dir=isolated_workspace, verify_files=True)
    assert not stale_res.ok
    assert "STALE_STATEMENT_SHA256" in stale_res.codes()

    # Rust dag_v2_gate blocks stale statement_sha256 (SCHEMA_VALID) and OWED -> DERIVED via derives (TERMS_SUPPLIED)
    _materialize_gate_store(isolated_workspace, repo_root)
    der_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json"
    der = json.loads(der_path.read_text(encoding="utf-8"))
    orig_stmt = der["statement"]
    der["statement"] = "Edited statement without updating statement_sha256."
    _write_json(der_path, der)

    rust_stale = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert rust_stale.returncode == 1
    assert rust_stale.json()["status"] == "BLOCKED"
    checks_stale = {c["id"]: c for c in rust_stale.json()["checks"]}
    assert checks_stale["SCHEMA_VALID"]["passed"] is False
    assert any("statement_sha256 mismatch" in f for f in checks_stale["SCHEMA_VALID"]["failures"])

    # Restore valid statement and convert supplies_terms -> derives (no supplies_terms edge for holds_on)
    der["statement"] = orig_stmt
    old_sup = make_edge_id("OWE-01", "supplies_terms", "DER-01")
    new_drv = make_edge_id("OWE-01", "derives", "DER-01")
    owe_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json"
    owe = json.loads(owe_path.read_text(encoding="utf-8"))
    owe["outgoing_edge_ids"] = [new_drv]
    der["incoming_edge_ids"] = [new_drv]
    _write_json(owe_path, owe)
    _write_json(der_path, der)
    old_edge_path = isolated_workspace / f"dag/v2/edges/{_shard_prefix(old_sup)}/{_fs_stem(old_sup)}.json"
    edge_obj = json.loads(old_edge_path.read_text(encoding="utf-8"))
    old_edge_path.unlink()
    edge_obj["edge_id"] = new_drv
    edge_obj["kind"] = "derives"
    _write_json(isolated_workspace / f"dag/v2/edges/{_shard_prefix(new_drv)}/{_fs_stem(new_drv)}.json", edge_obj)

    rust_derives = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert rust_derives.returncode == 1
    assert rust_derives.json()["status"] == "BLOCKED"
    checks_drv = {c["id"]: c for c in rust_derives.json()["checks"]}
    assert checks_drv["TERMS_SUPPLIED"]["passed"] is False
    assert any("MISSING_SUPPLIES_TERMS_EDGE" in f for f in checks_drv["TERMS_SUPPLIED"]["failures"])


def test_gate_receipt_inconsistent_pass_and_imagined_feeding_derived_blocked(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F3: Inconsistent PASS receipt and IMAGINED deductively feeding DERIVED fail closed."""
    base = make_valid_gate_receipt("DER-52")
    assert "INCONSISTENT_PASS_RECEIPT" in validate_gate_receipt(poison_gate_receipt_with_failed_check(base)).codes()
    assert "MISSING_GATE_CHECKS" in validate_gate_receipt(poison_gate_receipt_missing_check(base)).codes()

    _materialize_gate_store(isolated_workspace, repo_root, imagined_feeds_derived=True)
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["ACYCLIC_DEDUCTIVE"]["passed"] is False
    assert any("EPISTEMIC_ORDER_VIOLATION" in f for f in checks["ACYCLIC_DEDUCTIVE"]["failures"])


def test_proposal_snapshot_revision_conflict_and_corrupt_store_quarantined(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F3: Stale proposal snapshot_revision returns BLOCKED; corrupt store JSON returns QUARANTINED."""
    _materialize_gate_store(isolated_workspace, repo_root)
    owe_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json"
    owe = json.loads(owe_path.read_text(encoding="utf-8"))
    prop_path = isolated_workspace / "dag/v2/proposals/stale_prop.json"
    _write_json(prop_path, {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "proposal_id": "PROP-STALE-999",
        "snapshot_revision": 999,
        "target_kind": "node",
        "gate_status": "PENDING",
        "nodes": [owe],
        "edges": [],
    })
    res_prop = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--proposal", str(prop_path), "--json"),
    )
    assert res_prop.returncode == 1
    receipt_prop = res_prop.json()
    assert receipt_prop["status"] == "BLOCKED"
    checks_prop = {c["id"]: c for c in receipt_prop["checks"]}
    assert any("OPTIMISTIC_CONCURRENCY_MISMATCH" in f for f in checks_prop["SCHEMA_VALID"]["failures"])

    # Corrupt node JSON -> QUARANTINED
    owe_path.write_text("{corrupt-json", encoding="utf-8")
    res_corrupt = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_corrupt.returncode == 1
    assert res_corrupt.json()["status"] == "QUARANTINED"


def test_human_promotion_firewall_blocks_autonomous_promotion_without_human_signoff(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
) -> None:
    """F3 (M2 + human-promotion-firewall): LLM proposal verification cannot self-promote without human signoff."""
    lean_loc, rust_loc = _materialize_gate_store(isolated_workspace, repo_root)
    owe_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json"
    der01_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json"
    owe = json.loads(owe_path.read_text(encoding="utf-8"))
    der01 = json.loads(der01_path.read_text(encoding="utf-8"))

    self_eid = make_edge_id("OWE-01", "supplies_terms", "DER-SELF")
    owe_updated = copy.deepcopy(owe)
    owe_updated["outgoing_edge_ids"].append(self_eid)
    self_stmt = "Autonomous agent claim attempting self-promotion without human reviewer_ref."
    self_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-SELF",
        "code": "D9.99",
        "title": "Autonomous Self Promotion Candidate",
        "statement": self_stmt,
        "statement_sha256": compute_sha256_text(self_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "1_CORE",
        "holds_on": ["S0_neg_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [self_eid],
        "artifacts": [lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(self_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    self_doc = {
        "doc_id": "DOC-AGENT-SELF-01",
        "title": "Autonomous Self Promotion Doc",
        "rule_ids": ["RULE_01"],
        "terms_applied": ["S0_neg_host"],
        "rationale": "Staged without human reviewer_ref.",
        "countermodels_and_excluded_scope": ["Outside finite scope."],
        "witness_locators": [lean_loc],
        "approval_status": "PENDING",
    }
    self_doc["doc_sha256"] = _canonical_doc_sha256(self_doc)
    self_edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": self_eid,
        "from_id": "OWE-01",
        "to_id": "DER-SELF",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_neg_host"],
        "edge_terms_docs": [self_doc],
        "gate_status": "APPROVED",
        "note": "Autonomous self-promotion edge lacking human reviewer_ref.",
    }
    _write_json(isolated_workspace / "dag/v2/proposals/PROP-AGENT-SELF-PROMOTE.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "proposal_id": "PROP-AGENT-SELF-PROMOTE",
        "snapshot_revision": 1,
        "actor_ref": "agent:autonomous-llm",
        "target_kind": "subgraph",
        "gate_status": "APPROVED",
        "nodes": [owe_updated, self_node],
        "edges": [self_edge],
        "terms_docs": [],
    })

    preview_dir = isolated_workspace / "apps/codex_reader/web/public/preview"
    _write_json(preview_dir / "manifest.json", {"git_revision": "rev-0001", "node_count": 2, "open_obligation_count": 1})
    _write_json(preview_dir / "claims.json", [owe, der01])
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

            prop_resp = client.propose_node({
                "proposal_id": "PROP-AGENT-SELF-NODE",
                "snapshot_revision": 1,
                "actor_ref": "agent:autonomous-llm",
                "target_kind": "node",
                "gate_status": "APPROVED",
                "node": self_node,
                "nodes": [self_node],
                "edges": [],
            })
            assert prop_resp.status_code in {200, 201, 202, 400, 403, 422}
            staged_id = "PROP-AGENT-SELF-PROMOTE"
            if prop_resp.status_code in {200, 201, 202}:
                prop_data = client.require_json(prop_resp, expected_status=prop_resp.status_code)
                assert prop_data.get("authority_effect") == "None"
                assert prop_data.get("gate_status") != "APPROVED"
                assert prop_data.get("promotion_status") != "PROMOTED"
                staged_id = str(prop_data.get("proposal_id") or staged_id)

            resp = client.verify_proposal(staged_id)
            assert resp.status_code in {200, 422}
            data = client.require_json(resp, expected_status=resp.status_code)
            if resp.status_code == 200:
                assert data.get("authority_effect") == "None"
                assert data.get("promotion_status") != "PROMOTED"
                assert data.get("promotion_status") in {
                    "PACKET_ONLY",
                    "AWAITING_HUMAN_SIGNOFF",
                    "BLOCKED",
                    "QUARANTINED",
                }
            else:
                assert data.get("error") == "GATE_BLOCKED"
                details = data.get("details") or {}
                assert details.get("gate_status") in {"BLOCKED", "QUARANTINED_UNVERIFIED"}

            der_self_shard = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-SELF')}/{_fs_stem('DER-SELF')}.json"
            assert not der_self_shard.exists()
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5)
        if proc.stderr is not None:
            proc.stderr.close()
