"""Tier 1 E2E tests for F2: Bidirectional Doubly-Linked Edge-Terms-Evidence Array."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from jsonschema import Draft202012Validator
import pytest

from fixtures import make_edge_terms_doc, make_valid_dag_v2_graph
from harness import (
    DAG_V2_SCHEMA_VERSION,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    run_dag_v2_gate,
    validate_edge_terms_doc,
    validate_edge_transition_v2,
    validate_graph_invariants,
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


def _copy_taxonomy(ws: Path, repo_root: Path) -> None:
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())


def _write_lean_witness(ws: Path) -> dict[str, Any]:
    lean_rel = "lean4/EdgeWitness.lean"
    lean_text = "theorem edge_witness_sound : True := trivial\n"
    (ws / lean_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / lean_rel).write_text(lean_text, encoding="utf-8", newline="\n")
    lean_sha = compute_sha256_bytes(lean_text.encode("utf-8"))
    _write_json(ws / "dag/v2/receipts/lean_edge_witness.json", {
        "verified": True,
        "source": lean_rel,
        "source_sha256": lean_sha,
        "direct_imports": {},
        "import_closure": {},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"edge_witness_sound": ["propext"]},
    })
    return {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "EdgeWitness",
        "file": lean_rel,
        "theorems": ["edge_witness_sound"],
        "receipt_path": "dag/v2/receipts/lean_edge_witness.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": lean_sha,
    }


def _make_node(
    nid: str,
    code: str,
    bucket: str,
    *,
    holds_on: list[str],
    defines_terms: list[str],
    outgoing: list[str],
    incoming: list[str],
    artifacts: list[dict[str, Any]],
) -> dict[str, Any]:
    stmt = f"Claim {nid} holds on declared finite carrier."
    stmt_sha = compute_sha256_text(stmt)
    return {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": nid,
        "code": code,
        "title": f"Node {nid}",
        "statement": stmt,
        "statement_sha256": stmt_sha,
        "bucket": bucket,
        "status_detail": "LEAN4_VERIFIED" if bucket == "DERIVED" else ("SUPPLIED_HOST_TERMS" if bucket == "OWED" else "PLANNED_STAGE"),
        "layer": "1_CORE",
        "holds_on": holds_on,
        "defines_terms": defines_terms,
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
        "outgoing_edge_ids": outgoing,
        "incoming_edge_ids": incoming,
        "artifacts": artifacts,
        "revision": 1,
        "gate_status": "APPROVED" if bucket == "DERIVED" else "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": stmt_sha,
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }


def _write_sharded_store(
    ws: Path,
    repo_root: Path,
    nodes: list[dict[str, Any]],
    edges: list[dict[str, Any]],
    terms_docs: list[dict[str, Any]],
    terms_catalog: dict[str, str],
) -> None:
    _copy_taxonomy(ws, repo_root)
    for node in nodes:
        nid = node["id"]
        _write_json(ws / f"dag/v2/nodes/{_shard_prefix(nid)}/{_fs_stem(nid)}.json", node)
    for edge in edges:
        eid = edge["edge_id"]
        _write_json(ws / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)
    for doc in terms_docs:
        did = doc["doc_id"]
        _write_json(ws / f"dag/v2/terms_docs/{_shard_prefix(did)}/{_fs_stem(did)}.json", doc)
    _write_json(ws / "dag/v2/indexes/terms_catalog.json", terms_catalog)
    _write_json(ws / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(ws / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "Edge Evidence Test Store",
        "description": "Synthetic store for F2 edge tests.",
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
            "supports": "Synthetic F2 test",
            "does_not_support": "External generalization",
            "narrowest_defensible_claim": "Edge linking and docs",
            "next_test_needed": "Tier 2 adversarial edge checks",
        },
        "review_checkpoints": [],
        "subject_systems_ref": "dag/taxonomy/subject_systems.json",
        "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
        "source_graphs_ref": "indexes/source_graphs_tfqm.json",
        "terms_catalog_ref": "indexes/terms_catalog.json",
        "counts": {
            "nodes": len(nodes),
            "edges": len(edges),
            "terms_docs": len(terms_docs),
            "terms_catalog": len(terms_catalog),
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    })


def test_doubly_linked_outgoing_and_incoming_edge_indices(isolated_workspace: Path) -> None:
    """F2: Every EdgeTransitionV2 links symmetrically into from.outgoing_edge_ids and to.incoming_edge_ids."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    validate_graph_invariants(graph, base_dir=isolated_workspace, verify_files=True).raise_if_failed("doubly-linked")

    node_map = {n["id"]: n for n in graph["nodes"]}
    for edge in graph["edges"]:
        eid = edge["edge_id"]
        assert eid in node_map[edge["from_id"]]["outgoing_edge_ids"]
        assert eid in node_map[edge["to_id"]]["incoming_edge_ids"]


def test_all_five_edge_kinds_and_is_deductive_polarity(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2: All 5 edge kinds validate with exact is_deductive polarity against Python and JSON Schema."""
    schema = json.loads((repo_root / "dag/v2/schemas/dag_v2.schema.json").read_text(encoding="utf-8"))
    edge_val = Draft202012Validator({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/EdgeTransitionV2",
    })
    witness = _write_lean_witness(isolated_workspace)
    doc = {
        "doc_id": "DOC-POLARITY-01",
        "title": "Polarity Check Doc",
        "rule_ids": ["RULE_EDGE_01"],
        "terms_applied": ["S0_host"],
        "rationale": "Validates edge polarity.",
        "countermodels_and_excluded_scope": ["Outside finite scope."],
        "witness_locators": [witness],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:reviewer",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)

    for kind in ("derives", "supplies_terms", "extends_to", "discharges", "motivates_bridge"):
        is_deductive = kind != "motivates_bridge"
        edge = {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": make_edge_id("OWE-01", kind, "DER-02"),
            "from_id": "OWE-01",
            "to_id": "DER-02",
            "kind": kind,
            "is_deductive": is_deductive,
            "terms_applied": ["S0_host"] if is_deductive else [],
            "edge_terms_docs": [doc] if is_deductive else [],
            "gate_status": "APPROVED",
            "note": f"Valid {kind} edge.",
        }
        validate_edge_transition_v2(edge, base_dir=isolated_workspace, verify_files=True).raise_if_failed(kind)
        errs = list(edge_val.iter_errors(edge))
        assert not errs, f"Schema error on {kind}: {[e.message for e in errs]}"


def test_approved_edge_terms_doc_with_countermodels_and_witnesses(isolated_workspace: Path) -> None:
    """F2: Approved EdgeTermsDoc carries rule_ids, terms_applied, countermodels, witnesses, and reviewer_ref."""
    witness = _write_lean_witness(isolated_workspace)
    doc = make_edge_terms_doc(
        "DOC-COUNTERMODEL-01",
        ["S0_host"],
        [witness],
        rule_ids=["RULE_TERMS_SUPPLY_001"],
        rationale="Step verified on finite carrier.",
    )
    validate_edge_terms_doc(doc, base_dir=isolated_workspace, verify_files=True).raise_if_failed("EdgeTermsDoc")
    assert doc["countermodels_and_excluded_scope"]
    assert doc["reviewer_ref"]


def test_rust_gate_verifies_inline_and_referenced_terms_docs(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2: dag_v2_gate verifies both inline EdgeTermsDoc objects and doc_id refs under terms_docs/."""
    witness = _write_lean_witness(isolated_workspace)
    inline_doc = {
        "doc_id": "DOC-INLINE-01",
        "title": "Inline Supply Evidence",
        "rule_ids": ["RULE_01"],
        "terms_applied": ["S0_host"],
        "rationale": "Inline terms supply.",
        "countermodels_and_excluded_scope": ["Infinite carriers excluded."],
        "witness_locators": [witness],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:reviewer",
    }
    inline_doc["doc_sha256"] = _canonical_doc_sha256(inline_doc)

    ref_doc = {
        "doc_id": "DOC-REF-02",
        "title": "Referenced Derivation Evidence",
        "rule_ids": ["RULE_02"],
        "terms_applied": ["S0_host"],
        "rationale": "Referenced derivation step stored in terms_docs/.",
        "countermodels_and_excluded_scope": ["Unbounded depth excluded."],
        "witness_locators": [witness],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:reviewer",
    }
    ref_doc["doc_sha256"] = _canonical_doc_sha256(ref_doc)

    e1_id = make_edge_id("OWE-01", "supplies_terms", "DER-01")
    e2_id = make_edge_id("OWE-01", "supplies_terms", "DER-02")
    e3_id = make_edge_id("DER-01", "derives", "DER-02")

    nodes = [
        _make_node("OWE-01", "O1", "OWED", holds_on=["S0_host"], defines_terms=["S0_host"], outgoing=[e1_id, e2_id], incoming=[], artifacts=[witness]),
        _make_node("DER-01", "D1", "DERIVED", holds_on=["S0_host"], defines_terms=[], outgoing=[e3_id], incoming=[e1_id], artifacts=[witness]),
        _make_node("DER-02", "D2", "DERIVED", holds_on=["S0_host"], defines_terms=[], outgoing=[], incoming=[e2_id, e3_id], artifacts=[witness]),
    ]
    edges = [
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": e1_id,
            "from_id": "OWE-01",
            "to_id": "DER-01",
            "kind": "supplies_terms",
            "is_deductive": True,
            "terms_applied": ["S0_host"],
            "edge_terms_docs": [inline_doc],
            "gate_status": "APPROVED",
            "note": "Inline EdgeTermsDoc.",
        },
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": e2_id,
            "from_id": "OWE-01",
            "to_id": "DER-02",
            "kind": "supplies_terms",
            "is_deductive": True,
            "terms_applied": ["S0_host"],
            "edge_terms_docs": [inline_doc],
            "gate_status": "APPROVED",
            "note": "Supplies host terms to DER-02.",
        },
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": e3_id,
            "from_id": "DER-01",
            "to_id": "DER-02",
            "kind": "derives",
            "is_deductive": True,
            "terms_applied": ["S0_host"],
            "edge_terms_docs": ["DOC-REF-02"],
            "gate_status": "APPROVED",
            "note": "Referenced EdgeTermsDoc via doc_id.",
        },
    ]
    _write_sharded_store(isolated_workspace, repo_root, nodes, edges, [ref_doc], {"S0_host": "OWE-01"})

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("dag_v2_gate inline + referenced terms_docs")
    receipt = res.json()
    assert receipt["status"] == "PASS"
    checks = {c["id"]: c for c in receipt["checks"]}
    assert checks["BIDIRECTIONAL_LINK_INTACT"]["passed"] is True
    assert checks["EDGE_DOCS_COMPLETE"]["passed"] is True


def test_motivates_bridge_allowed_alongside_deductive_edge_without_docs(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2: Non-deductive motivates_bridge with empty docs passes alongside deductive edges."""
    witness = _write_lean_witness(isolated_workspace)
    doc = {
        "doc_id": "DOC-ALONGSIDE-01",
        "title": "Supplies Terms Alongside Bridge",
        "rule_ids": ["RULE_01"],
        "terms_applied": ["S0_host"],
        "rationale": "Deductive support for DER-01.",
        "countermodels_and_excluded_scope": ["Finite scope."],
        "witness_locators": [witness],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:reviewer",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)

    # Python structural check: IMG-01 motivates DER-01 alongside deductive OWE-01 -> DER-01
    py_sup = make_edge_id("OWE-01", "supplies_terms", "DER-01")
    py_bridge = make_edge_id("IMG-01", "motivates_bridge", "DER-01")
    py_graph = {
        "nodes": [
            _make_node("OWE-01", "O1", "OWED", holds_on=["S0_host"], defines_terms=["S0_host"], outgoing=[py_sup], incoming=[], artifacts=[witness]),
            _make_node("IMG-01", "I1", "IMAGINED", holds_on=["T_img"], defines_terms=["T_img"], outgoing=[py_bridge], incoming=[], artifacts=[]),
            _make_node("DER-01", "D1", "DERIVED", holds_on=["S0_host"], defines_terms=[], outgoing=[], incoming=[py_sup, py_bridge], artifacts=[witness]),
        ],
        "edges": [
            {
                "schema_version": DAG_V2_SCHEMA_VERSION,
                "edge_id": py_sup,
                "from_id": "OWE-01",
                "to_id": "DER-01",
                "kind": "supplies_terms",
                "is_deductive": True,
                "terms_applied": ["S0_host"],
                "edge_terms_docs": [doc],
                "gate_status": "APPROVED",
                "note": "Deductive support.",
            },
            {
                "schema_version": DAG_V2_SCHEMA_VERSION,
                "edge_id": py_bridge,
                "from_id": "IMG-01",
                "to_id": "DER-01",
                "kind": "motivates_bridge",
                "is_deductive": False,
                "terms_applied": [],
                "edge_terms_docs": [],
                "gate_status": "APPROVED",
                "note": "Heuristic motivation alongside deductive supply.",
            },
        ],
    }
    validate_graph_invariants(py_graph, base_dir=isolated_workspace, verify_files=True).raise_if_failed(
        "motivates_bridge alongside deductive edge (Python)"
    )

    # Rust dag_v2_gate check: DER-01 receives deductive supplies_terms and emits motivates_bridge -> IMG-01 with docs=[]
    e_sup = make_edge_id("OWE-01", "supplies_terms", "DER-01")
    e_bridge = make_edge_id("DER-01", "motivates_bridge", "IMG-01")
    nodes = [
        _make_node("OWE-01", "O1", "OWED", holds_on=["S0_host"], defines_terms=["S0_host"], outgoing=[e_sup], incoming=[], artifacts=[witness]),
        _make_node("DER-01", "D1", "DERIVED", holds_on=["S0_host"], defines_terms=[], outgoing=[e_bridge], incoming=[e_sup], artifacts=[witness]),
        _make_node("IMG-01", "I1", "IMAGINED", holds_on=["T_img"], defines_terms=["T_img"], outgoing=[], incoming=[e_bridge], artifacts=[]),
    ]
    edges = [
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": e_sup,
            "from_id": "OWE-01",
            "to_id": "DER-01",
            "kind": "supplies_terms",
            "is_deductive": True,
            "terms_applied": ["S0_host"],
            "edge_terms_docs": [doc],
            "gate_status": "APPROVED",
            "note": "Deductive support.",
        },
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": e_bridge,
            "from_id": "DER-01",
            "to_id": "IMG-01",
            "kind": "motivates_bridge",
            "is_deductive": False,
            "terms_applied": [],
            "edge_terms_docs": [],
            "gate_status": "APPROVED",
            "note": "Heuristic motivation without edge_terms_docs.",
        },
    ]
    _write_sharded_store(
        isolated_workspace,
        repo_root,
        nodes,
        edges,
        [],
        {"S0_host": "OWE-01", "T_img": "IMG-01"},
    )

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("motivates_bridge alongside deductive edge")
    assert res.json()["status"] == "PASS"


def test_hyperedge_premise_group_ids_supported_in_sharded_store(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2: Hyperedge premise_group_ids (EDGE::<group>::<kind>::<to_id>) pass schema and Rust gate."""
    witness = _write_lean_witness(isolated_workspace)
    doc = {
        "doc_id": "DOC-HYPER-01",
        "title": "Hyperedge Premise Group Evidence",
        "rule_ids": ["RULE_HYPER_01"],
        "terms_applied": ["S0_host"],
        "rationale": "Joint premise group GRP-01 supports DER-02.",
        "countermodels_and_excluded_scope": ["Missing group member."],
        "witness_locators": [witness],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:reviewer",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)

    e_sup = make_edge_id("OWE-01", "supplies_terms", "DER-02")
    e_hyper = "EDGE::GRP-01::derives::DER-02"
    nodes = [
        _make_node("OWE-01", "O1", "OWED", holds_on=["S0_host"], defines_terms=["S0_host"], outgoing=[e_sup, e_hyper], incoming=[], artifacts=[witness]),
        _make_node("DER-02", "D2", "DERIVED", holds_on=["S0_host"], defines_terms=[], outgoing=[], incoming=[e_sup, e_hyper], artifacts=[witness]),
    ]
    edges = [
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": e_sup,
            "from_id": "OWE-01",
            "to_id": "DER-02",
            "kind": "supplies_terms",
            "is_deductive": True,
            "terms_applied": ["S0_host"],
            "edge_terms_docs": [doc],
            "gate_status": "APPROVED",
            "note": "Supplies host terms.",
        },
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": e_hyper,
            "from_id": "OWE-01",
            "to_id": "DER-02",
            "kind": "derives",
            "is_deductive": True,
            "premise_group_ids": ["GRP-01"],
            "terms_applied": ["S0_host"],
            "edge_terms_docs": [doc],
            "gate_status": "APPROVED",
            "note": "Hyperedge premise group GRP-01.",
        },
    ]
    _write_sharded_store(isolated_workspace, repo_root, nodes, edges, [], {"S0_host": "OWE-01"})

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("hyperedge premise_group_ids")
    assert res.json()["status"] == "PASS"
