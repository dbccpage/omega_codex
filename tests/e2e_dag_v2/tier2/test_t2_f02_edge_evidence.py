"""Tier 2 boundary & adversarial E2E tests for F2: Edge-Terms-Evidence (E1, E2, E3, E4)."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
from typing import Any

import pytest

from fixtures import (
    make_valid_dag_v2_graph,
    poison_e1_empty_edge_docs,
    poison_e1_pending_edge_doc_on_derived,
    poison_e2_asymmetric_edge_link,
    poison_e3_deductive_cycle,
    poison_e4_motivates_bridge_marked_deductive,
)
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


def _materialize_two_node_store(
    ws: Path,
    repo_root: Path,
    *,
    doc_approval: str = "APPROVED",
    include_reviewer: bool = True,
    tamper_doc_sha: bool = False,
    empty_docs: bool = False,
    drop_incoming_link: bool = False,
    edge_kind: str = "supplies_terms",
    is_deductive: bool = True,
) -> tuple[str, dict[str, Any]]:
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())

    lean_rel = "lean4/EdgeNeg.lean"
    lean_bytes = b"theorem edge_neg_sound : True := trivial\n"
    (ws / lean_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / lean_rel).write_bytes(lean_bytes)
    lean_sha = compute_sha256_bytes(lean_bytes)
    _write_json(ws / "dag/v2/receipts/lean_edge_neg.json", {
        "verified": True,
        "source": lean_rel,
        "source_sha256": lean_sha,
        "direct_imports": {},
        "import_closure": {},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"edge_neg_sound": ["propext"]},
    })
    lean_loc = {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "EdgeNeg",
        "file": lean_rel,
        "theorems": ["edge_neg_sound"],
        "receipt_path": "dag/v2/receipts/lean_edge_neg.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": lean_sha,
    }

    eid = make_edge_id("OWE-01", edge_kind, "DER-01")
    owe_stmt = "Host terms S0_edge_host."
    der_stmt = "Derived claim under S0_edge_host."
    owe = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-01",
        "code": "O0.1",
        "title": "Edge Host",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_edge_host"],
        "defines_terms": ["S0_edge_host"],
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
        "title": "Edge Derived",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_VERIFIED",
        "layer": "1_CORE",
        "holds_on": ["S0_edge_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [] if drop_incoming_link else [eid],
        "artifacts": [lean_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(der_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc: dict[str, Any] = {
        "doc_id": "DOC-NEG-01",
        "title": "Edge Negative Control Doc",
        "rule_ids": ["RULE_01"],
        "terms_applied": ["S0_edge_host"],
        "rationale": "Edge verification check.",
        "countermodels_and_excluded_scope": ["Outside finite scope."],
        "witness_locators": [lean_loc],
        "approval_status": doc_approval,
    }
    if include_reviewer:
        doc["reviewer_ref"] = "human:jeremy"
    doc["doc_sha256"] = ("f" * 64) if tamper_doc_sha else _canonical_doc_sha256(doc)

    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "OWE-01",
        "to_id": "DER-01",
        "kind": edge_kind,
        "is_deductive": is_deductive,
        "terms_applied": ["S0_edge_host"],
        "edge_terms_docs": [] if empty_docs else [doc],
        "gate_status": "APPROVED",
        "note": "Test edge.",
    }
    for n in (owe, der):
        _write_json(ws / f"dag/v2/nodes/{_shard_prefix(n['id'])}/{_fs_stem(n['id'])}.json", n)
    _write_json(ws / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)
    _write_json(ws / "dag/v2/indexes/terms_catalog.json", {"S0_edge_host": "OWE-01"})
    _write_json(ws / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(ws / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "F2 Negative Store",
        "description": "Negative control store for F2.",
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
            "supports": "F2 negative control",
            "does_not_support": "Empirical claims",
            "narrowest_defensible_claim": "Gate blocks defective edges",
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
    return eid, lean_loc


def test_e1_empty_pending_and_rejected_edge_terms_docs_blocked(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2/E1: Empty, PENDING, and REJECTED edge_terms_docs[] fail closed as BLOCKED."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    assert "EMPTY_EDGE_TERMS_DOCS" in validate_graph_invariants(poison_e1_empty_edge_docs(graph)).codes()
    assert "UNAPPROVED_EDGE_TERMS_DOC" in validate_graph_invariants(poison_e1_pending_edge_doc_on_derived(graph)).codes()

    _materialize_two_node_store(isolated_workspace, repo_root, empty_docs=True)
    res_empty = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_empty.returncode == 1
    checks_empty = {c["id"]: c for c in res_empty.json()["checks"]}
    assert checks_empty["EDGE_DOCS_COMPLETE"]["passed"] is False
    assert any("MISSING_EDGE_DOCS" in f for f in checks_empty["EDGE_DOCS_COMPLETE"]["failures"])

    _materialize_two_node_store(isolated_workspace, repo_root, doc_approval="REJECTED")
    res_rej = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_rej.returncode == 1
    checks_rej = {c["id"]: c for c in res_rej.json()["checks"]}
    assert any("UNAPPROVED_EDGE_DOC" in f for f in checks_rej["EDGE_DOCS_COMPLETE"]["failures"])


def test_e2_asymmetric_outgoing_or_incoming_links_fail_closed(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2/E2: Missing incoming_edge_ids or outgoing_edge_ids fails with ASYMMETRIC_EDGE_LINK."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    assert "ASYMMETRIC_EDGE_LINK" in validate_graph_invariants(poison_e2_asymmetric_edge_link(graph)).codes()

    _materialize_two_node_store(isolated_workspace, repo_root, drop_incoming_link=True)
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["BIDIRECTIONAL_LINK_INTACT"]["passed"] is False
    assert any("ASYMMETRIC_EDGE_LINK" in f for f in checks["BIDIRECTIONAL_LINK_INTACT"]["failures"])


def test_e3_deductive_cycle_rejected_while_motivates_bridge_cycle_isolated(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2/E3: Deductive cycle fails ACYCLIC_DEDUCTIVE, while non-deductive motivates_bridge back-edge does not."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    assert "CYCLE_IN_DEDUCTIVE_GRAPH" in validate_graph_invariants(poison_e3_deductive_cycle(graph)).codes()

    # Non-deductive cycle: OWE-01 -> DER-01 (supplies_terms), DER-01 -> OWE-01 (motivates_bridge)
    eid_sup, _ = _materialize_two_node_store(isolated_workspace, repo_root)
    eid_bridge = make_edge_id("DER-01", "motivates_bridge", "OWE-01")

    owe_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json"
    der_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json"
    owe = json.loads(owe_path.read_text(encoding="utf-8"))
    der = json.loads(der_path.read_text(encoding="utf-8"))
    owe["incoming_edge_ids"].append(eid_bridge)
    der["outgoing_edge_ids"].append(eid_bridge)
    _write_json(owe_path, owe)
    _write_json(der_path, der)

    bridge_edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid_bridge,
        "from_id": "DER-01",
        "to_id": "OWE-01",
        "kind": "motivates_bridge",
        "is_deductive": False,
        "terms_applied": [],
        "edge_terms_docs": [],
        "gate_status": "APPROVED",
        "note": "Non-deductive back-edge motivating host refinement.",
    }
    _write_json(isolated_workspace / f"dag/v2/edges/{_shard_prefix(eid_bridge)}/{_fs_stem(eid_bridge)}.json", bridge_edge)

    res_bridge = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("motivates_bridge cycle isolated from ACYCLIC_DEDUCTIVE")
    assert res_bridge.json()["status"] == "PASS"

    # Now mutate back-edge to deductive 'discharges' -> ACYCLIC_DEDUCTIVE must fail
    eid_cyc = make_edge_id("DER-01", "discharges", "OWE-01")
    (isolated_workspace / f"dag/v2/edges/{_shard_prefix(eid_bridge)}/{_fs_stem(eid_bridge)}.json").unlink()
    owe["incoming_edge_ids"] = [eid_cyc]
    der["outgoing_edge_ids"] = [eid_cyc]
    _write_json(owe_path, owe)
    _write_json(der_path, der)
    sup_edge = json.loads((isolated_workspace / f"dag/v2/edges/{_shard_prefix(eid_sup)}/{_fs_stem(eid_sup)}.json").read_text(encoding="utf-8"))
    cyc_edge = copy.deepcopy(sup_edge)
    cyc_edge.update({
        "edge_id": eid_cyc,
        "from_id": "DER-01",
        "to_id": "OWE-01",
        "kind": "discharges",
        "is_deductive": True,
        "note": "Poisoned deductive cycle edge.",
    })
    _write_json(isolated_workspace / f"dag/v2/edges/{_shard_prefix(eid_cyc)}/{_fs_stem(eid_cyc)}.json", cyc_edge)

    res_cyc = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_cyc.returncode == 1
    checks = {c["id"]: c for c in res_cyc.json()["checks"]}
    assert checks["ACYCLIC_DEDUCTIVE"]["passed"] is False
    assert any("DEDUCTIVE_CYCLE_DETECTED" in f for f in checks["ACYCLIC_DEDUCTIVE"]["failures"])


def test_e4_motivates_bridge_marked_deductive_or_sole_derived_support_rejected(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2/E4: motivates_bridge with is_deductive=True or sole support of DERIVED fails closed."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    assert "NON_DEDUCTIVE_CONFLATION" in validate_graph_invariants(poison_e4_motivates_bridge_marked_deductive(graph)).codes()

    # Sole support of DERIVED via motivates_bridge (while DERIVED holds_on OWE-01)
    _materialize_two_node_store(
        isolated_workspace,
        repo_root,
        edge_kind="motivates_bridge",
        is_deductive=True,
    )
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is False
    assert checks["TERMS_SUPPLIED"]["passed"] is False

    # Python graph check: DERIVED with only motivates_bridge incoming edge -> BRIDGE_DISCHARGING_DERIVED
    bad_graph = make_valid_dag_v2_graph(isolated_workspace)
    der52 = bad_graph["nodes"][1]
    e_sup_id = bad_graph["edges"][0]["edge_id"]
    bad_graph["edges"][0]["kind"] = "motivates_bridge"
    bad_graph["edges"][0]["is_deductive"] = False
    bad_graph["edges"][0]["edge_id"] = make_edge_id("OWE-01", "motivates_bridge", "DER-52")
    bad_graph["nodes"][0]["outgoing_edge_ids"] = [bad_graph["edges"][0]["edge_id"]]
    der52["incoming_edge_ids"] = [
        bad_graph["edges"][0]["edge_id"] if eid == e_sup_id else eid for eid in der52["incoming_edge_ids"]
    ]
    assert "BRIDGE_DISCHARGING_DERIVED" in validate_graph_invariants(bad_graph).codes()


def test_tampered_doc_sha256_and_missing_reviewer_ref_blocked(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2: Tampered doc_sha256 fails SCHEMA_VALID; missing reviewer_ref fails EDGE_DOCS_COMPLETE."""
    _materialize_two_node_store(
        isolated_workspace,
        repo_root,
        include_reviewer=False,
        tamper_doc_sha=True,
    )
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is False
    assert any("doc_sha256 mismatch" in f for f in checks["SCHEMA_VALID"]["failures"])
    assert checks["EDGE_DOCS_COMPLETE"]["passed"] is False
    assert any("missing non-empty reviewer_ref" in f for f in checks["EDGE_DOCS_COMPLETE"]["failures"])


def test_duplicate_edge_id_and_self_loop_rejected(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2: Duplicate edge_id and self-loop (from_id == to_id) are rejected."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    dup_node = copy.deepcopy(graph["nodes"][0])
    dup_node["outgoing_edge_ids"].append(dup_node["outgoing_edge_ids"][0])
    assert "DUPLICATE_EDGE_ID" in validate_dag_node_v2(dup_node).codes()

    dup_graph = copy.deepcopy(graph)
    dup_graph["edges"].append(copy.deepcopy(dup_graph["edges"][0]))
    assert "DUPLICATE_EDGE_ID" in validate_graph_invariants(dup_graph).codes()

    _materialize_two_node_store(isolated_workspace, repo_root)
    self_eid = make_edge_id("OWE-01", "derives", "OWE-01")
    owe_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json"
    owe = json.loads(owe_path.read_text(encoding="utf-8"))
    owe["outgoing_edge_ids"].append(self_eid)
    owe["incoming_edge_ids"].append(self_eid)
    _write_json(owe_path, owe)
    _write_json(isolated_workspace / f"dag/v2/edges/{_shard_prefix(self_eid)}/{_fs_stem(self_eid)}.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": self_eid,
        "from_id": "OWE-01",
        "to_id": "OWE-01",
        "kind": "derives",
        "is_deductive": True,
        "terms_applied": ["S0_edge_host"],
        "edge_terms_docs": [],
        "gate_status": "APPROVED",
        "note": "Self-loop edge.",
    })
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is False
    assert any("self-loop forbidden" in f for f in checks["SCHEMA_VALID"]["failures"])


def test_rust_duplicate_edge_id_shard_and_mismatched_premise_group_ids_rejected(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2: Rust dag_v2_gate rejects duplicate edge_id across shard files and mismatched hyperedge premise_group_ids."""
    eid, lean_loc = _materialize_two_node_store(isolated_workspace, repo_root)
    canon_edge_path = isolated_workspace / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json"
    canon_edge = json.loads(canon_edge_path.read_text(encoding="utf-8"))
    dup_edge_path = isolated_workspace / "dag/v2/edges/ff/dup_edge.json"
    _write_json(dup_edge_path, canon_edge)

    res_dup = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_dup.returncode == 1
    receipt_dup = res_dup.json()
    assert receipt_dup["status"] == "QUARANTINED"
    checks_dup = {c["id"]: c for c in receipt_dup["checks"]}
    assert checks_dup["SCHEMA_VALID"]["passed"] is False
    assert any("Duplicate edge_id" in f for f in checks_dup["SCHEMA_VALID"]["failures"])

    dup_edge_path.unlink()
    bad_grp_eid = "EDGE::BAD-GRP::derives::DER-01"
    owe_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json"
    der_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json"
    owe = json.loads(owe_path.read_text(encoding="utf-8"))
    der = json.loads(der_path.read_text(encoding="utf-8"))
    owe["outgoing_edge_ids"].append(bad_grp_eid)
    der["incoming_edge_ids"].append(bad_grp_eid)
    _write_json(owe_path, owe)
    _write_json(der_path, der)

    doc = {
        "doc_id": "DOC-BAD-GRP-01",
        "title": "Mismatched Hyperedge Group Evidence",
        "rule_ids": ["RULE_01"],
        "terms_applied": ["S0_edge_host"],
        "rationale": "Tests mismatched premise_group_ids.",
        "countermodels_and_excluded_scope": ["Outside finite scope."],
        "witness_locators": [lean_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    _write_json(
        isolated_workspace / f"dag/v2/edges/{_shard_prefix(bad_grp_eid)}/{_fs_stem(bad_grp_eid)}.json",
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": bad_grp_eid,
            "from_id": "OWE-01",
            "to_id": "DER-01",
            "kind": "derives",
            "is_deductive": True,
            "premise_group_ids": ["GRP-01"],
            "terms_applied": ["S0_edge_host"],
            "edge_terms_docs": [doc],
            "gate_status": "APPROVED",
            "note": "Mismatched hyperedge premise_group_ids.",
        },
    )

    res_grp = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_grp.returncode == 1
    receipt_grp = res_grp.json()
    assert receipt_grp["status"] == "BLOCKED"
    checks_grp = {c["id"]: c for c in receipt_grp["checks"]}
    assert checks_grp["SCHEMA_VALID"]["passed"] is False
    assert any("non-canonical edge_id" in f for f in checks_grp["SCHEMA_VALID"]["failures"])
