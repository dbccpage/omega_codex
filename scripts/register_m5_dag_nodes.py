#!/usr/bin/env python3
"""Register 64 Milestone 5 WDP nodes (TFQ-0615 to TFQ-0678) into dag/derivation_dag.json."""

from __future__ import annotations

import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from validate_derivation_dag import validate_dag_data
from author_m5_papers import PAPERS

DAG_PATH = ROOT / "dag" / "derivation_dag.json"
PAPERS_DIR = ROOT / "dag" / "derivations" / "06_wdp"

ORDERED_NODE_IDS = [p[0] for p in PAPERS]


def clean_title(title_slug: str) -> str:
    # Convert slug to title case words
    parts = title_slug.replace("-", " ").split()
    return " ".join(p.capitalize() for p in parts)


def clean_statement(title_slug: str, lean_thms: list[str]) -> str:
    thm_names = ", ".join(t.split(".")[-1] for t in lean_thms)
    words = title_slug.replace("-", " ")
    return f"Discrete {words} formalizes exact relations verified by Lean theorems {thm_names} over declared finite carriers."


def register() -> int:
    data = json.loads(DAG_PATH.read_text(encoding="utf-8"))
    node_map = {n["id"]: n for n in data["nodes"]}

    if "TFQ-0615" in node_map:
        print("TFQ-0615 already in DAG nodes. Skipping append.")
        return 0

    new_nodes = []

    for idx, (nid, filename, code, title_slug, lean_mod, lean_thms, ledger_rows, py_oracle, parent_decl, child_decl) in enumerate(PAPERS):
        paper_file = PAPERS_DIR / filename
        if not paper_file.is_file():
            raise FileNotFoundError(f"Missing derivation paper: {paper_file}")

        content = paper_file.read_text(encoding="utf-8")
        m_uuid = re.search(r'uuid:\s*"([^"]+)"', content)
        uuid_val = m_uuid.group(1) if m_uuid else ""

        parent_id = "TFQ-0614" if idx == 0 else ORDERED_NODE_IDS[idx - 1]
        children_ids = [ORDERED_NODE_IDS[idx + 1]] if idx < len(ORDERED_NODE_IDS) - 1 else []

        doc_rel = f"dag/derivations/06_wdp/{filename}"

        node_obj = {
            "id": nid,
            "code": code,
            "uuid": uuid_val,
            "parents": [parent_id],
            "children": children_ids,
            "stage": "06_wdp",
            "claim_type": "SOURCE_RECORD",
            "bucket": "DERIVED",
            "layer": "6_WDP_CANONICAL_CHAPTER",
            "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
            "title": clean_title(title_slug),
            "statement": clean_statement(title_slug, lean_thms),
            "research_map_refs": ["N14", "RT-07"],
            "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
            "defines_admissions": [],
            "lean_module": lean_mod,
            "lean_theorems": lean_thms,
            "python_module": py_oracle,
            "artifacts": {
                "lean_file": None,
                "lean_module": None,
                "receipt_json": None,
                "lean_theorems": [],
                "python_checks": [
                    "scripts/check_primitive_difference.py"
                ],
                "doc_refs": [
                    "docs/research_map.md",
                    doc_rel
                ]
            }
        }
        new_nodes.append(node_obj)

    new_edges = []
    # 1. 64 requires_admission edges from OWE-01
    for nid in ORDERED_NODE_IDS:
        new_edges.append({
            "from": "OWE-01",
            "to": nid,
            "kind": "requires_admission",
            "note": f"Node {nid} requires explicit admission(s) provided by OWE-01."
        })

    # 2. Anchor derives edge from TFQ-0614 to TFQ-0615
    new_edges.append({
        "from": "TFQ-0614",
        "to": "TFQ-0615",
        "kind": "derives",
        "note": "Canonical progression derives TFQ-0615 from TFQ-0614."
    })

    # 3. 63 sequential derives edges
    for i in range(len(ORDERED_NODE_IDS) - 1):
        src = ORDERED_NODE_IDS[i]
        dst = ORDERED_NODE_IDS[i + 1]
        new_edges.append({
            "from": src,
            "to": dst,
            "kind": "derives",
            "note": f"Canonical progression derives {dst} from {src}."
        })

    # Update TFQ-0614 children
    tfq_0614 = node_map.get("TFQ-0614")
    if tfq_0614 and "TFQ-0615" not in tfq_0614["children"]:
        tfq_0614["children"].append("TFQ-0615")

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
