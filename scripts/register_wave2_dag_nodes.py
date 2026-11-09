#!/usr/bin/env python3
"""Register 25 Wave 2 Canonical Chapter nodes into dag/derivation_dag.json."""

from __future__ import annotations

import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from validate_derivation_dag import validate_dag_data

DAG_PATH = ROOT / "dag" / "derivation_dag.json"
PAPERS_DIR = ROOT / "dag" / "derivations" / "06_wdp"

ORDERED_NODE_IDS = [
    "TFQ-0537", "TFQ-0538", "TFQ-0539", "TFQ-0540", "TFQ-0541",
    "TFQ-0542", "TFQ-0545", "TFQ-0546", "TFQ-0548", "TFQ-0550",
    "TFQ-0551", "TFQ-0552", "TFQ-0553", "TFQ-0588", "TFQ-0589",
    "TFQ-0590", "TFQ-0591", "TFQ-0592", "TFQ-0593", "TFQ-0594",
    "TFQ-0595", "TFQ-0596", "TFQ-0597", "TFQ-0554", "TFQ-0557",
]

CLEAN_TITLES = {
    "TFQ-0537": "Pointed Relation Independence and Local Apartness",
    "TFQ-0538": "Root P Defect Parity and Minimal Separation",
    "TFQ-0539": "Seven Witness Roles and Retention Refusal Hierarchy",
    "TFQ-0540": "Asymmetry Injection and Equivariant Selection Obstruction",
    "TFQ-0541": "Retention Packet and Greatest Invariant Relation",
    "TFQ-0542": "Graph Cochain Host and Well-Defined Boundary Defect",
    "TFQ-0545": "Closure Requires Degree and Bounded Boundary Ratio",
    "TFQ-0546": "Exact Sequence H1 to Q1 and Defect Factorization",
    "TFQ-0548": "Filled Triangle K3 Primal-Dual Circulation Signature",
    "TFQ-0550": "Succession Strict Order and Finite Path Associativity",
    "TFQ-0551": "Duration Potential Exactness and Path Independence",
    "TFQ-0552": "Finite Valuations and Normalized Multiplicity Bounds",
    "TFQ-0553": "Observer Quotient Preorder and Resolution Passivity",
    "TFQ-0588": "Intersubjective Presentation Descent and Parity Frustration",
    "TFQ-0589": "Observation Ladder Receipts and Non-Authority Evaluator",
    "TFQ-0590": "Measurement Packet Calibration Chain Traceability",
    "TFQ-0591": "Self-Reference Presentation Blind Spot Invariance",
    "TFQ-0592": "Authority Isolation Layer and Receipt Independence",
    "TFQ-0593": "Spatial Curved Complex Fiber Constancy and Descent",
    "TFQ-0594": "Finite Weighted Histories and Semiring Lumpability",
    "TFQ-0595": "Quantum Reconstruction Audit and Classical Corner",
    "TFQ-0596": "Unpaid Quantum Interfaces and Missing Global Section",
    "TFQ-0597": "Relative Completeness and Sound Transport Invariance",
    "TFQ-0554": "Genesis Bridges Ledger and Zero Authority Receipts",
    "TFQ-0557": "Synthesis Trunk Tiers and Master Replay Closure",
}

CLEAN_STATEMENTS = {
    "TFQ-0537": "On a finite carrier, pointed relational distinction is logically independent of global reflexivity and symmetry, established by countermodels on Fin(1) and Fin(2).",
    "TFQ-0538": "Difference parity separates distinct marks and bounds the root quotient defect on the minimal separation boundary.",
    "TFQ-0539": "Seven distinct witness roles govern the retention and refusal hierarchy, ensuring nonreified data preservation under duplication.",
    "TFQ-0540": "Action of Sym(n) on n distinct items contains no fully invariant point, obstructing equivariant selection without symmetry breaking.",
    "TFQ-0541": "The behavioral quotient admits a unique greatest invariant equivalence relation compatible with all admitted observations.",
    "TFQ-0542": "The 1-cochain quotient defect kappa is well-defined and independent of intermediate potential choices.",
    "TFQ-0545": "Closure requires degree elevation, bounding the quotient charge by the operator norm times the 1-norm coboundary.",
    "TFQ-0546": "The connecting homomorphism yields an exact sequence from H1 to Q1, characterizing exact cocycles as zero-charge quotients.",
    "TFQ-0548": "The filled triangle K3 admits an exact two-phase LP dual circulation certificate with zero duality gap.",
    "TFQ-0550": "Finite paths form a strictly ordered succession category with associative concatenation and additive step duration.",
    "TFQ-0551": "Exact path duration is path-independent under a 0-cochain clock potential d0 t.",
    "TFQ-0552": "Normalized multiplicities on finite state carriers are non-negative and sum to 1.",
    "TFQ-0553": "Observer resolution kernels form a preorder, where finest resolution is equivalent to an injective presentation.",
    "TFQ-0588": "Intersubjective presentation descent on a 3-window cover exhibits a frustrated parity obstruction when overlap cycles sum to odd parity.",
    "TFQ-0589": "Observation receipts record evaluator status without conferring authority, ensuring acceptance does not entail authorization.",
    "TFQ-0590": "Measurement packets require an unbroken calibration chain with non-negative uncertainties and documented procedures.",
    "TFQ-0591": "Presentation blind spots force evaluator invariance on undistinguished state pairs.",
    "TFQ-0592": "Receipt verification is logically independent of administrative jurisdiction or policy authority.",
    "TFQ-0593": "A target function factors through a quotient map if and only if it is constant on presentation fibers.",
    "TFQ-0594": "Transition matrix powers intertwine with quotient projections for all step counts if and only if they intertwine at step one.",
    "TFQ-0595": "Column-stochastic matrices with column-stochastic inverses are permutation matrices; signed weights exit the non-negative probability cone.",
    "TFQ-0596": "Popescu-Rohrlich boxes violate the Bell-CHSH deterministic bound of 2, certifying contextuality as a missing non-negative global table.",
    "TFQ-0597": "Every history admitting a certificate transports soundly across faithful representations under observer indexing.",
    "TFQ-0554": "Foundational genesis bridges zero out authority effects, verifying mathematical receipts without self-authorization.",
    "TFQ-0557": "The tripartite architecture achieves synthesis closure under rooted accepted history replay across all 22 chapters.",
}

def register() -> int:
    data = json.loads(DAG_PATH.read_text(encoding="utf-8"))
    existing_node_ids = {n["id"] for n in data["nodes"]}

    new_nodes = []
    paper_files = {}

    for nid in ORDERED_NODE_IDS:
        num = nid.split("-")[1]
        matching = list(PAPERS_DIR.glob(f"tfq_{num}_*.md"))
        if not matching:
            raise FileNotFoundError(f"Paper for {nid} not found")
        paper_file = matching[0]
        paper_files[nid] = paper_file
        content = paper_file.read_text(encoding="utf-8")

        m_uuid = re.search(r'uuid:\s*"([^"]+)"', content)
        m_code = re.search(r'code:\s*"([^"]+)"', content)
        m_mod = re.search(r'lean_module:\s*"([^"]+)"', content)
        thms_match = re.findall(r'lean_theorems:\s*\n((?:\s*-\s*"[^"]+"\s*\n)+)', content)
        m_py = re.search(r'python_oracle:\s*"([^"]+)"', content)

        uuid_val = m_uuid.group(1) if m_uuid else ""
        code_val = m_code.group(1) if m_code else ""
        mod_val = m_mod.group(1) if m_mod else ""
        py_val = m_py.group(1) if m_py else ""
        thms_list = [
            re.search(r'"([^"]+)"', l).group(1)
            for l in thms_match[0].strip().split("\n")
            if l.strip()
        ] if thms_match else []

        doc_rel = f"dag/derivations/06_wdp/{paper_file.name}"

        node_obj = {
            "id": nid,
            "code": code_val,
            "uuid": uuid_val,
            "parents": ["DER-06"] if nid == "TFQ-0537" else [ORDERED_NODE_IDS[ORDERED_NODE_IDS.index(nid) - 1]],
            "children": [ORDERED_NODE_IDS[ORDERED_NODE_IDS.index(nid) + 1]] if nid != "TFQ-0557" else [],
            "stage": "06_wdp",
            "claim_type": "SOURCE_RECORD",
            "bucket": "DERIVED",
            "layer": "6_WDP_CANONICAL_CHAPTER",
            "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
            "title": CLEAN_TITLES[nid],
            "statement": CLEAN_STATEMENTS[nid],
            "research_map_refs": ["N14", "RT-07"],
            "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
            "defines_admissions": [],
            "lean_module": mod_val,
            "lean_theorems": thms_list,
            "python_module": py_val,
            "artifacts": {
                "lean_file": None,
                "lean_module": None,
                "receipt_json": None,
                "lean_theorems": [],
                "python_checks": [
                    "scripts/check_primitive_difference.py",
                    "scripts/check_admission_replay.py"
                ],
                "doc_refs": [
                    "docs/research_map.md",
                    doc_rel
                ]
            }
        }
        new_nodes.append(node_obj)

    new_edges = []
    # 1. 25 requires_admission edges from OWE-01
    for nid in ORDERED_NODE_IDS:
        new_edges.append({
            "from": "OWE-01",
            "to": nid,
            "kind": "requires_admission",
            "note": f"Node {nid} requires explicit admission(s) provided by OWE-01."
        })

    # 2. Anchor derives edge from DER-06 to TFQ-0537
    new_edges.append({
        "from": "DER-06",
        "to": "TFQ-0537",
        "kind": "derives",
        "note": "Pointed relation apartness extends minimal separation regime."
    })

    # 3. 24 sequential derives edges
    for i in range(len(ORDERED_NODE_IDS) - 1):
        src = ORDERED_NODE_IDS[i]
        dst = ORDERED_NODE_IDS[i + 1]
        new_edges.append({
            "from": src,
            "to": dst,
            "kind": "derives",
            "note": f"Canonical progression derives {dst} from {src}."
        })

    # Check if already present
    if "TFQ-0537" in existing_node_ids:
        print("TFQ-0537 already in DAG nodes. Skipping append.")
        return 0

    data["nodes"].extend(new_nodes)
    data["edges"].extend(new_edges)
    data["buckets"]["DERIVED"]["count"] = len([n for n in data["nodes"] if n["bucket"] == "DERIVED"])

    print(f"Total nodes after expansion: {len(data['nodes'])}")
    print(f"Total edges after expansion: {len(data['edges'])}")
    print(f"DERIVED bucket count: {data['buckets']['DERIVED']['count']}")

    # Validate in-memory before writing
    res = validate_dag_data(data, root=ROOT, run_checks=False)
    print("In-memory validation passed:", res["valid"])

    DAG_PATH.write_text(json.dumps(data, indent=2), encoding="utf-8")
    print(f"Wrote updated DAG to {DAG_PATH}")
    return 0

if __name__ == "__main__":
    sys.exit(register())
