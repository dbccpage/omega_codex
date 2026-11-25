"""Deterministic DAG v2 graph, locator, EdgeTermsDoc, and GateReceipt builders."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
from typing import Any

from harness.contracts import (
    DAG_V2_SCHEMA_VERSION,
    GATE_RECEIPT_SCHEMA_VERSION,
    REQUIRED_GATE_CHECKS,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
)


def make_all_9_locators(workspace: Path | None = None) -> list[dict[str, Any]]:
    """Build valid ArtifactLocator records covering all 9 union kinds.

    If `workspace` is provided, real files are materialized on disk so `verify_files=True`
    verifies genuine SHA-256 digests and paths.
    """
    disk_rel = "dag/v2/evidence/der52_note.md"
    lean_rel = "lean/OmegaCodex/RetentionState.lean"
    rust_rel = "code/rust/src/checks/checks_g03/src/retention.rs"
    cas_rel = "storage/blobs/der52_bundle.bin"

    disk_bytes = b"# DER-52 Evidence\n\nDeterministic retention state witness.\n"
    lean_bytes = b"theorem retention_bit_sound : True := trivial\n"
    rust_bytes = b"#[test]\nfn test_retention_state_bit() { assert_eq!(1 + 1, 2); }\n"
    cas_bytes = b"OMEGA-CODEX-CAS-OBJECT-V2"

    if workspace is not None:
        for rel, data in (
            (disk_rel, disk_bytes),
            (lean_rel, lean_bytes),
            (rust_rel, rust_bytes),
            (cas_rel, cas_bytes),
        ):
            target = workspace / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)

    return [
        {
            "kind": "local_disk",
            "role": "doc_refs",
            "path": disk_rel,
            "line_start": 1,
            "line_end": 3,
            "content_sha256": compute_sha256_bytes(disk_bytes),
            "symbol": "DER-52",
        },
        {
            "kind": "git_blob",
            "role": "doc_refs",
            "repo": "omega_codex",
            "commit_sha": "e742ac52d0a40000000000000000000000000001",
            "path": disk_rel,
            "git_blob_sha": "a" * 40,
            "line_start": 1,
            "line_end": 3,
        },
        {
            "kind": "lean_decl",
            "role": "lean_theorems",
            "module": "OmegaCodex.RetentionState",
            "file": lean_rel,
            "theorems": ["retention_bit_sound"],
            "receipt_path": "dag/v2/receipts/lean_der52.json",
            "allowed_axioms": ["propext", "Quot.sound"],
            "source_sha256": compute_sha256_bytes(lean_bytes),
        },
        {
            "kind": "rust_check",
            "role": "rust_checks",
            "crate": "checks_g03",
            "target": "validate_derivation_dag",
            "test_name": "test_retention_state_bit",
            "file": rust_rel,
            "receipt_path": "dag/v2/receipts/rust_der52.json",
            "bound_sha256": compute_sha256_bytes(rust_bytes),
        },
        {
            "kind": "vector_store",
            "role": "semantic_index",
            "provider": "openai",
            "store_id": "anomalon_vec_store_001",
            "file_id": "file-der52-0001",
            "chunk_id": "chunk-0001",
            "embedding_text_sha256": compute_sha256_text("DER-52 retention state bit theorem"),
        },
        {
            "kind": "postgres_pgvector",
            "role": "memory_row",
            "dsn_alias": "supabase_primary",
            "schema": "omega_memory",
            "table": "claim_versions",
            "primary_key": "DER-52@rev-0001",
            "snapshot_revision": 1,
        },
        {
            "kind": "graph_db",
            "role": "topology_mirror",
            "engine": "neo4j",
            "node_uri": "neo4j://omega-codex/nodes/DER-52",
            "query": "MATCH (n:Claim {id: 'DER-52'}) RETURN n",
        },
        {
            "kind": "object_storage",
            "role": "cas_bundle",
            "provider": "vercel_blob",
            "bucket": "omega-codex-private",
            "storage_key": cas_rel,
            "content_sha256": compute_sha256_bytes(cas_bytes),
            "byte_size": len(cas_bytes),
        },
        {
            "kind": "external_uri",
            "role": "reference_paper",
            "scheme": "zenodo",
            "uri": "https://zenodo.org/records/1234567",
            "identifier": "10.5281/zenodo.1234567",
            "cached_cas_sha256": compute_sha256_bytes(cas_bytes),
            "triage_disposition": "ADMITTED_REFERENCE",
        },
    ]


def make_edge_terms_doc(
    doc_id: str,
    terms_applied: list[str],
    witness_locators: list[dict[str, Any]],
    *,
    approval_status: str = "APPROVED",
    rule_ids: list[str] | None = None,
    rationale: str = "All upstream holds_on terms are supplied and verified by Lean/Rust witnesses.",
) -> dict[str, Any]:
    """Create a deterministic EdgeTermsDoc object with canonical Rust-compatible doc_sha256."""
    rules = rule_ids or ["RULE_TERMS_SUPPLY_001", "RULE_LEAN_CORE_4_33"]
    countermodels = ["Excluded outside finite operational closure S0_lean_core_host."]
    witnesses = copy.deepcopy(witness_locators)
    payload = {
        "doc_id": doc_id,
        "title": f"Edge Terms Evidence {doc_id}",
        "rule_ids": rules,
        "terms_applied": terms_applied,
        "rationale": rationale,
        "countermodels_and_excluded_scope": countermodels,
        "witness_locators": witnesses,
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return {
        **payload,
        "approval_status": approval_status,
        "doc_sha256": hashlib.sha256(encoded).hexdigest(),
        "reviewer_ref": "human:jeremy:2026-11-25",
    }


def _make_node(
    node_id: str,
    *,
    code: str,
    title: str,
    statement: str,
    bucket: str,
    status_detail: str,
    layer: str,
    holds_on: list[str],
    defines_terms: list[str],
    subjects: list[dict[str, str]],
    artifacts: list[dict[str, Any]],
    gate_status: str = "APPROVED",
    revision: int = 1,
) -> dict[str, Any]:
    return {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": node_id,
        "code": code,
        "title": title,
        "statement": statement,
        "statement_sha256": compute_sha256_text(statement),
        "bucket": bucket,
        "status_detail": status_detail,
        "layer": layer,
        "holds_on": holds_on,
        "defines_terms": defines_terms,
        "subjects": subjects,
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [],
        "artifacts": artifacts,
        "revision": revision,
        "gate_status": gate_status,
    }


def _link_edge(
    node_map: dict[str, dict[str, Any]],
    *,
    from_id: str,
    to_id: str,
    kind: str,
    terms_applied: list[str],
    docs: list[dict[str, Any]],
    gate_status: str = "APPROVED",
    note: str = "",
) -> dict[str, Any]:
    edge_id = make_edge_id(from_id, kind, to_id)
    node_map[from_id]["outgoing_edge_ids"].append(edge_id)
    node_map[to_id]["incoming_edge_ids"].append(edge_id)
    return {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": edge_id,
        "from_id": from_id,
        "to_id": to_id,
        "kind": kind,
        "is_deductive": kind != "motivates_bridge",
        "terms_applied": terms_applied,
        "edge_terms_docs": docs,
        "gate_status": gate_status,
        "gate_receipt_sha256": compute_sha256_text(edge_id),
        "note": note,
    }


def make_valid_dag_v2_graph(workspace: Path | None = None) -> dict[str, Any]:
    """Create a valid, doubly-linked, acyclic multi-domain DAG v2 graph."""
    locators = make_all_9_locators(workspace)
    lean_and_rust = [locators[2], locators[3]]

    owe_01 = _make_node(
        "OWE-01",
        code="S0.1",
        title="Lean Core Host Terms",
        statement="Host carries S0_lean_core_host under finite Lean 4.33.0 operational terms.",
        bucket="OWED",
        status_detail="SUPPLIED_HOST_TERMS",
        layer="0_HOST_AND_ADMISSIONS",
        holds_on=["S0_lean_core_host"],
        defines_terms=["S0_lean_core_host", "S4_retention_state_bit"],
        subjects=[
            {"system": "MSC2020", "code": "03B38", "label": "type-theory"},
            {"system": "PhilPapers", "code": "epistemology", "label": "epistemology"},
        ],
        artifacts=[locators[0], locators[3]],
        gate_status="APPROVED",
    )
    der_52 = _make_node(
        "DER-52",
        code="D4.52",
        title="Retention State Bit Separation",
        statement="Under S0_lean_core_host and S4_retention_state_bit, L1 retention state bits separate distinct records.",
        bucket="DERIVED",
        status_detail="LEAN4_AND_RUST_VERIFIED",
        layer="4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        holds_on=["S0_lean_core_host", "S4_retention_state_bit"],
        defines_terms=[],
        subjects=[
            {"system": "MSC2020", "code": "68Q45", "label": "finite-state-behavior"},
            {"system": "PhySH", "code": "01f70d47-cbac-4b5a-8ff9-0768e722511b", "label": "quantum-formalism"},
        ],
        artifacts=locators,
        gate_status="APPROVED",
    )
    der_102 = _make_node(
        "DER-102",
        code="D5.102",
        title="Additive Cost Target Bound",
        statement="From DER-52 separation, additive cost target preserves finite monotonicity.",
        bucket="DERIVED",
        status_detail="LEAN4_VERIFIED",
        layer="5_INTERNAL_METATHEORY",
        holds_on=["S0_lean_core_host", "S4_retention_state_bit"],
        defines_terms=[],
        subjects=[
            {"system": "MSC2020", "code": "90C", "label": "optimization"},
            {"system": "IEEE", "code": "control-systems", "label": "control-systems"},
        ],
        artifacts=lean_and_rust,
        gate_status="APPROVED",
    )
    img_01 = _make_node(
        "IMG-01",
        code="I7.1",
        title="Cosmological Horizon Bridge Motivation",
        statement="Motivates analogy between finite retention state bounds and cosmological horizon entropy.",
        bucket="IMAGINED",
        status_detail="PLANNED_STAGE",
        layer="7_IMAGINED_COSMOS_EXTENSION",
        holds_on=["S0_lean_core_host"],
        defines_terms=[],
        subjects=[
            {"system": "PhySH", "code": "6287ac05-d956-4c3c-9882-8ea7a798f964", "label": "general-relativity"},
            {"system": "ATLA", "code": "systematic-theology", "label": "systematic-theology"},
        ],
        artifacts=[locators[0]],
        gate_status="OWED",
    )

    nodes = [owe_01, der_52, der_102, img_01]
    node_map = {n["id"]: n for n in nodes}

    e1 = _link_edge(
        node_map,
        from_id="OWE-01",
        to_id="DER-52",
        kind="supplies_terms",
        terms_applied=["S0_lean_core_host", "S4_retention_state_bit"],
        docs=[
            make_edge_terms_doc(
                "DOC-OWE01-DER52-01",
                ["S0_lean_core_host", "S4_retention_state_bit"],
                lean_and_rust,
            )
        ],
        note="Supplies host and retention terms to DER-52.",
    )
    e2 = _link_edge(
        node_map,
        from_id="DER-52",
        to_id="DER-102",
        kind="derives",
        terms_applied=["S0_lean_core_host", "S4_retention_state_bit"],
        docs=[
            make_edge_terms_doc(
                "DOC-DER52-DER102-01",
                ["S0_lean_core_host", "S4_retention_state_bit"],
                lean_and_rust,
            )
        ],
        note="Derives additive cost bound from DER-52.",
    )
    e3 = _link_edge(
        node_map,
        from_id="DER-102",
        to_id="IMG-01",
        kind="motivates_bridge",
        terms_applied=[],
        docs=[],
        gate_status="APPROVED",
        note="Non-deductive analogical motivation bridge.",
    )

    return {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "snapshot_revision": "rev-0001",
        "nodes": nodes,
        "edges": [e1, e2, e3],
        "taxonomy_reviews": [
            {
                "node_id": n["id"],
                "reviewed_statement_sha256": n["statement_sha256"],
                "review_comparison": "shared-lean-declarations",
            }
            for n in nodes
        ],
    }


def make_valid_gate_receipt(
    target_id: str = "DER-52",
    target_kind: str = "node",
    *,
    axioms: list[str] | None = None,
    uses_sorry: bool = False,
) -> dict[str, Any]:
    """Build a valid fail-closed GateReceipt with all 9 required checks passing."""
    checks = [{"name": name, "status": "PASS", "detail": "verified"} for name in REQUIRED_GATE_CHECKS]
    return {
        "schema_version": GATE_RECEIPT_SCHEMA_VERSION,
        "target_id": target_id,
        "target_kind": target_kind,
        "status": "PASS",
        "checks": checks,
        "lean_verification": {
            "toolchain": "leanprover/lean4:v4.33.0",
            "axioms": axioms if axioms is not None else ["propext", "Quot.sound"],
            "uses_sorry": uses_sorry,
        },
        "receipt_sha256": compute_sha256_text(f"{target_kind}:{target_id}:PASS"),
        "evaluated_at_utc": "2026-11-25T09:30:00Z",
    }


# --- Poisoned Negative-Control Builders (E1, E2, E3, E4, E5, E9, GateReceipt) ---


def poison_e1_empty_edge_docs(graph: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(graph)
    bad["edges"][1]["edge_terms_docs"] = []
    return bad


def poison_e1_pending_edge_doc_on_derived(graph: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(graph)
    bad["edges"][1]["edge_terms_docs"][0]["approval_status"] = "PENDING"
    return bad


def poison_e2_asymmetric_edge_link(graph: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(graph)
    edge_id = bad["edges"][1]["edge_id"]
    to_id = bad["edges"][1]["to_id"]
    for node in bad["nodes"]:
        if node["id"] == to_id:
            node["incoming_edge_ids"] = [eid for eid in node["incoming_edge_ids"] if eid != edge_id]
    return bad


def poison_e3_deductive_cycle(graph: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(graph)
    node_map = {n["id"]: n for n in bad["nodes"]}
    cycle_edge = _link_edge(
        node_map,
        from_id="DER-102",
        to_id="OWE-01",
        kind="discharges",
        terms_applied=["S0_lean_core_host"],
        docs=copy.deepcopy(bad["edges"][0]["edge_terms_docs"]),
        note="Poisoned back-edge creating deductive cycle OWE-01 -> DER-52 -> DER-102 -> OWE-01",
    )
    bad["edges"].append(cycle_edge)
    return bad


def poison_e4_motivates_bridge_marked_deductive(graph: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(graph)
    bad["edges"][2]["is_deductive"] = True
    return bad


def poison_e5_missing_or_stale_locator(
    graph: dict[str, Any],
    workspace: Path,
    *,
    mode: str = "missing",
) -> dict[str, Any]:
    bad = copy.deepcopy(graph)
    target = workspace / "dag/v2/evidence/der52_note.md"
    if mode == "missing":
        if target.exists():
            target.unlink()
    elif mode == "hash_mismatch":
        target.write_bytes(b"TAMPERED-CONTENT-MISMATCH")
    else:
        raise ValueError(f"Unknown mode: {mode}")
    return bad


def poison_e9_stale_statement_sha(graph: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(graph)
    for node in bad["nodes"]:
        if node["id"] == "DER-52":
            node["statement"] = "Edited statement text without updating statement_sha256."
    return bad


def poison_gate_receipt_with_failed_check(receipt: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(receipt)
    bad["checks"][4]["status"] = "FAIL"
    return bad


def poison_gate_receipt_missing_check(receipt: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(receipt)
    bad["checks"] = bad["checks"][:-1]
    return bad


def poison_gate_receipt_classical_choice(receipt: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(receipt)
    bad["lean_verification"]["axioms"] = ["propext", "Classical.choice"]
    return bad


def poison_gate_receipt_sorry(receipt: dict[str, Any]) -> dict[str, Any]:
    bad = copy.deepcopy(receipt)
    bad["lean_verification"]["uses_sorry"] = True
    return bad
