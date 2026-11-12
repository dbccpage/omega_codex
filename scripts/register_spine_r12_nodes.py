#!/usr/bin/env python3
"""Register the spine rung 1-2 nodes DER-400..403 and OWE-200..202 in dag/derivation_dag.json.

The four DERIVED nodes are read from their papers in dag/derivations/06_wdp/ (front matter
for code, title, parents, children, Lean module, theorems and checks; section 1.2 for the
statement), and their Lean inventory rows from the receipts. The three OWED nodes are
written here. The script is idempotent: nodes and edges that are already present are
replaced, not duplicated. Standard library only.

Usage: python scripts/register_spine_r12_nodes.py
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DAG_PATH = ROOT / "dag" / "derivation_dag.json"
PAPERS = ROOT / "dag" / "derivations" / "06_wdp"
DERIVED = ["DER-400", "DER-401", "DER-402", "DER-403"]

OWED = [
    {
        "id": "OWE-200",
        "code": "SPINE-R12-PRICING-PRINCIPLES-HOST-STATUS",
        "title": "Host status of the pricing principles: whether excluded middle, Boolean comprehension, unique choice and unique choice into Bool are provable, refutable or independent in Lean core without choice",
        "statement": "OWED: DER-400 states that each of the four cells into the located reading Bl is equivalent to BoolComp, that BoolComp is equivalent to EM together with UniqueChoiceBool, and that the locatedness schema over observer apartnesses is equivalent to WLEM together with UniqueChoiceBool. DER-402 states that extracting the pointing of a single-edge relation as data is equivalent to UniqueChoice. These are prices: each cell or extraction is reduced to a named principle. Not carried: any statement that one of EM, WLEM, BoolComp, UniqueChoice or UniqueChoiceBool is unprovable, or independent, in Lean core without Classical.choice. That is a metatheoretic statement about the host and is not a Lean theorem in this repository. Discharge: a recorded model or a cited metatheorem for each principle, with the host it applies to. Until then \"priced\" means \"equivalent to the named principle\" and nothing more.",
        "parents": ["DER-400", "DER-402"],
        "research_map_refs": ["N03", "N05"],
    },
    {
        "id": "OWE-201",
        "code": "SPINE-R1-TWONESS-OUTSIDE-THREE-CLASSES",
        "title": "Two-ness outside the three comparison classes of DER-401: a host-wide statement that no construction from a one-point supply yields two distinct points",
        "statement": "OWED: DER-401 shows, in Lean core, that two-ness (a pair a != b, equivalently an embedded Bool) is not created by maps, by any property kept along the morphisms of DER-102 that holds of some object, or by the formers Unit, Empty, product, function space, subtype, quotient, dependent pair and dependent function over a sort with at most one point; and that it enters at sum, Prop and two-constructor inductives. Not carried: a statement covering every host construction, for example a syntactic universe closed under all formers of the host with an interpretation lemma, or a parametricity argument. Two-ness therefore stays borrowed from the host (OWE-01, OWE-02) on rung 1 of the spine, and DER-401 records where it can and cannot enter within the three stated classes.",
        "parents": ["DER-401"],
        "research_map_refs": ["N03", "N05"],
    },
    {
        "id": "OWE-202",
        "code": "SPINE-R1-UNORDERED-POINTING-EXTRACTION",
        "title": "Pointing extraction for an unordered single pair: the price of producing the two ends of a symmetric single-edge relation as data",
        "statement": "OWED: DER-402 prices the ordered case: producing the pointing (a, b) of a Prop-valued relation that holds exactly at (a, b) with a != b is equivalent to UniqueChoice, and costs nothing from a one-occurrence quiver or a Boolean table on an enumerated carrier. Not carried: the unordered case, where the relation holds exactly at (a, b) and (b, a); there the pair is determined only up to the exchange, and producing an ordered pair is a selection, not a unique choice. Discharge: a Lean statement of the price of the unordered extraction (for example as unique choice into the two-element quotient together with a selection principle), or a recorded obstruction.",
        "parents": ["DER-402", "DER-331"],
        "research_map_refs": ["N03", "N05"],
    },
]

DISCHARGE_NOTES = {
    "OWE-44": (
        "DER-400",
        "Reduction recorded 2026-11-12 (DER-400, WitnessedDifference.LocatedCellPrices): each of the four "
        "cells is equivalent to BoolComp, which is equivalent to EM together with UniqueChoiceBool "
        "(cell_a_bl_iff, cell_bs_bl_iff, cell_bc_bl_iff, cell_f_bl_iff, boolComp_iff, open_cells_priced). "
        "The cells are therefore priced, not derived free and not refuted; whether the principle is "
        "provable in the host is OWE-200. The status of this node is left OPEN_PROOF_OBLIGATION until "
        "the DAG has a status for a priced obligation.",
    ),
    "OWE-45": (
        "DER-403",
        "Discharge recorded 2026-11-12 (DER-403, WitnessedDifference.HornAbovePointConverse): "
        "transfers_above_point_imp_entails_forces_singleton holds for every carrier alpha : Type with no "
        "DecidableEq argument, with axioms propext and Quot.sound. The status of this node is left "
        "OPEN_PROOF_OBLIGATION until the DAG has a status for a discharged obligation.",
    ),
}


def front_matter(text: str) -> dict:
    m = re.match(r"---\n(.*?)\n---\n", text.replace("\r\n", "\n"), re.S)
    if not m:
        raise ValueError("no front matter")
    out: dict = {}
    key = None
    for line in m.group(1).split("\n"):
        if re.match(r"^[A-Za-z_]+:", line):
            key, _, rest = line.partition(":")
            rest = rest.strip()
            out[key] = json.loads(rest) if rest.startswith('"') else ([] if rest in ("", "[]") else rest)
        elif line.startswith("  - ") and key is not None:
            out.setdefault(key, [])
            if isinstance(out[key], list):
                out[key].append(json.loads(line[4:].strip()))
    return out


def statement(text: str) -> str:
    m = re.search(r"### 1\.2[^\n]*\n(?:.*?\n)*?> (In lean4/.*)\n", text.replace("\r\n", "\n"))
    if not m:
        raise ValueError("no proposed statement in section 1.2")
    return m.group(1).strip()


def main() -> int:
    dag = json.loads(DAG_PATH.read_bytes().decode("utf-8"))
    nodes = dag["nodes"]
    ids = {n["id"] for n in nodes}
    new_nodes, new_edges, inventory = [], [], []
    for nid in DERIVED:
        num = nid.split("-")[1]
        paper = next(PAPERS.glob(f"der_{num}_*.md"))
        text = paper.read_text(encoding="utf-8")
        fm = front_matter(text)
        receipt = json.loads((ROOT / fm["receipt"]).read_text(encoding="utf-8"))
        new_nodes.append({
            "id": nid,
            "code": fm["code"],
            "bucket": "DERIVED",
            "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
            "layer": fm["dag_layer"],
            "title": fm["title"],
            "statement": statement(text),
            "research_map_refs": ["N03", "N05"],
            "unpriced_inputs_or_admissions": sorted(
                {k for k, v in dag["admissions_catalog"].items() if v in fm["parents"]} | {"S0_lean_core_host"}),
            "defines_admissions": [],
            "artifacts": {
                "lean_file": fm["lean_file"],
                "lean_module": fm["lean_module"],
                "receipt_json": fm["receipt"],
                "lean_theorems": fm["lean_theorems"],
                "python_checks": fm["python_checks"],
                "rust_modules": ["code/rust/src/spine/supply.rs"],
                "doc_refs": ["docs/codex_spine.md", str(paper.relative_to(ROOT)).replace("\\", "/")],
            },
        })
        axioms = sorted({a for t in receipt.get("theorems", receipt.get("axioms", {})) for a in
                         (t.get("axioms", []) if isinstance(t, dict) else [])} or receipt.get("allowed_axioms", []))
        inventory.append({
            "module": fm["lean_module"],
            "source": fm["lean_file"],
            "receipt": fm["receipt"],
            "theorems_checked": len(fm["lean_theorems"]),
            "allowed_axioms": sorted(receipt.get("allowed_axioms", axioms)),
        })
        for p in fm["parents"]:
            kind = "requires_admission" if p.startswith("OWE-") else "derives"
            new_edges.append({"from": p, "to": nid, "kind": kind,
                              "note": f"{nid} uses {p}; see {paper.name} section 1.3."})
    for o in OWED:
        new_nodes.append({
            "id": o["id"], "code": o["code"], "title": o["title"], "bucket": "OWED",
            "status_detail": "OPEN_PROOF_OBLIGATION", "layer": "6_OWED_BRIDGES",
            "research_map_refs": o["research_map_refs"], "statement": o["statement"],
            "unpriced_inputs_or_admissions": ["S0_lean_core_host"], "defines_admissions": [], "artifacts": {},
        })
        new_edges.append({"from": "OWE-01", "to": o["id"], "kind": "requires_admission",
                          "note": "stated in Lean 4.33 core (S0_lean_core_host)."})
        for p in o["parents"]:
            new_edges.append({"from": p, "to": o["id"], "kind": "motivates_bridge",
                              "note": f"{p} leaves this open; see the statement of {o['id']}."})
    for owe, (der, note) in DISCHARGE_NOTES.items():
        new_edges.append({"from": der, "to": owe, "kind": "motivates_bridge", "note": note})

    new_ids = {n["id"] for n in new_nodes}
    dag["nodes"] = [n for n in nodes if n["id"] not in new_ids] + new_nodes
    keys = {(e["from"], e["to"], e["kind"]) for e in new_edges}
    dag["edges"] = [e for e in dag["edges"] if (e["from"], e["to"], e["kind"]) not in keys] + new_edges
    for owe, (der, note) in DISCHARGE_NOTES.items():
        node = next(n for n in dag["nodes"] if n["id"] == owe)
        marker = " Reduction recorded 2026-11-12" if owe == "OWE-44" else " Discharge recorded 2026-11-12"
        node["statement"] = node["statement"].split(marker)[0].rstrip() + " " + note
    inv = dag["lean_inventory"]
    mods = {r["module"] for r in inventory}
    dag["lean_inventory"] = [r for r in inv if r.get("module") not in mods] + inventory
    missing = [p for n in new_nodes for e in new_edges if e["to"] == n["id"]
               for p in [e["from"]] if p not in ids | new_ids]
    if missing:
        print("unknown parents:", sorted(set(missing)))
        return 1
    DAG_PATH.write_bytes((json.dumps(dag, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    for nid in DERIVED:
        paper = next(PAPERS.glob(f"der_{nid.split('-')[1]}_*.md"))
        t = paper.read_text(encoding="utf-8")
        t = t.replace("**The node is proposed and is not yet registered in `dag/derivation_dag.json`**; "
                      "this paper was written with the module, before registration.",
                      "Registered in `dag/derivation_dag.json` on 2026-11-12.")
        t = t.replace("The node has no statement field in `dag/derivation_dag.json` yet. Proposed text:",
                      "Statement as registered in `dag/derivation_dag.json`:")
        paper.write_text(t, encoding="utf-8", newline="\n")
    print(f"registered {len(new_nodes)} nodes, {len(new_edges)} edges, {len(inventory)} inventory rows")
    return 0


if __name__ == "__main__":
    sys.exit(main())
