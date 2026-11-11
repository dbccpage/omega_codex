#!/usr/bin/env python3
"""Append-only registration of the pointing floor node. Re-runnable: each step checks first.
Adapted from research/involution_primitive/sign_slice/sign_register.py. The lakefile root and
the checker tables were added by hand before this script (stage 1 of the template).

Usage: python3 floor_register.py <repo root> [node id]
Then run the two generators and restore CRLF on the three audit files.
The node id defaults to DER-331.

One-off migration record for DER-331, not a template. bump_literals replaces every
whole-number token equal to an old aggregate count in six test files, so an unrelated
literal with the same value is changed too; its diff was read by hand for this run. A later
slice should update the counts by key, not reuse this function. The constants below were
brought in line with the node after the review of PR #60 (41 theorems, 37 mutants).
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve()
NID = sys.argv[2] if len(sys.argv) > 2 else "DER-331"
MODULE = "WitnessedDifference.PointingFloor"
LEAN = "lean4/WitnessedDifference/PointingFloor.lean"
RECEIPT = "docs/wdp_pointing_floor_verification.json"
DOC = "docs/wdp_pointing_floor.md"
CODE = "WIR-POINTING-FLOOR-ONE-TOKEN-READING-A"
LAYER = "1_PRE_SEAL_MARK_AND_TORSOR"
TITLE = ("The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, "
         "and Reading A from One Occurrence Token with Unshared Ends")
PY_CHECKS = [
    "scripts/check_primitive_difference.py",
    "scripts/check_pointing_floor.py",
    "tests/test_check_pointing_floor.py",
    "tests/test_pointing_floor_mutations.py",
]
TEST_FILES = [
    "tests/test_derivation_dag.py", "tests/test_adversarial_dag_stress.py",
    "tests/test_dag_mutations.py", "tests/test_e2e_wdp_suite.py",
    "tests/test_test_gap_catalog.py", "tests/test_tripartite_correspondence_audit.py",
]

STATEMENT = (
    "In lean4/WitnessedDifference/PointingFloor.lean (sections C, D and F and the statement "
    "k5_padoa of research/involution_primitive/WirPrimitiveChecks.lean, the check file of the "
    "referee answer of 2026-11-11, taken over with their proofs; formal distinctions only, "
    "none an operational specification or a performed witnessing; a token is a term of a "
    "supplied sort, and that something occurred is not stated). (1) For a carrier and an "
    "ordered pair (a, b), the relation edge a b that relates a to b and nothing else is "
    "contained in every relation relating a to b (edge_least, edge_holds); its irreflexivity, "
    "the absence of the edge back, and a != b are one proposition (edge_irrefl_iff, "
    "edge_oneway_iff); so reading A of DER-103 holds of the setting rebuilt from carrier and "
    "pair exactly when a != b, and likewise the one-way property (rebuild_a_iff, "
    "rebuild_oneway_iff). (2) The pointing is not fixed by carrier, relation and "
    "irreflexivity: the path 0 -> 1 -> 2 pointed at its first and at its second edge shares "
    "all three and has no morphism of DER-102 in either direction (k2_padoa). (3) "
    "Irreflexivity is not recovered from the asserted edge, endpoint inequality and "
    "one-way-ness together: two settings on Fin 2 with the same pointing have all three, one "
    "with a loop and one without, and their relations differ at one diagonal place only "
    "(k5_padoa, k5_padoa_off_diagonal). (4) For a quiver (a sort of occurrences with source "
    "and target maps) the relation 'some occurrence runs from x to y' is irreflexive exactly "
    "when no occurrence has equal source and target (quiver_irrefl_iff). With unshared ends, "
    "vertex sort Oc x Bool, given the S0 host with Bool, an occurrence sort and one token, no additional relation or pointing need be supplied for this constructed setting to have reading A and the one-way property (own_ends_a_o); the inequality used is false != true of the host "
    "(own_ends_noloop, own_ends_bit_readout). Every quiver relation is the image of the "
    "unshared-ends relation under the gluing of ends, and irreflexivity says the gluing never "
    "joins the two ends of one occurrence (quiver_is_glued, irrefl_iff_glue_separates). (5) "
    "For half-occurrences with a partner map, the involution law makes the relation symmetric "
    "and excludes a one-way pair (half_symm, half_never_oneway); with the halves as vertices "
    "irreflexivity is fixed-point-freeness (half_self_irrefl_iff), which gives reading A "
    "without the involution law (half_a) and which the involution law alone does not give "
    "(half_law_allows_reflexive). The swap of the two unshared ends is a fixed-point-free "
    "involution, and its half relation is the symmetric closure of the quiver relation "
    "(deck_invol, deck_fixed_point_free, half_of_quiver). The half relation does not determine the direction: a quiver and its reverse have the same half relation (quiver_reverse_iff, half_reverse_iff), and the one-occurrence quiver from false to true on Bool and its reverse have quiver relations that are not equivalent (fwd_rev_quiver_differ, direction_not_recovered). Admissions: S0_lean_core_host, "
    "including Bool with two distinct constructors; the carrier, the ordered pair and a != b "
    "of items 1 to 3 enter as parameters and hypotheses or as concrete Fin fixtures, and the "
    "sort Oc with one term in items 4 and 5 as parameters, with the unshared-ends representation Oc x Bool as a chosen definition; own_ends_a_o is a conditional sufficiency statement and not a construction of two-ness, of an occurrence or of the representation. Not claimed: any minimum (no "
    "comparison class or cost measure is fixed under which one token is least); a derivation "
    "of two-ness; the pointing of a single-edge relation as data (pointing_of_single_edge is "
    "the propositional half); a formulation of irreflexivity without a readout; the "
    "Bool-valued relation and its price (OWE-44); the one-way property as a tenth reading of "
    "DER-103."
)

EDGES = [
    ("OWE-01", "requires_admission",
     "Lean 4.33 core is the host logic (S0_lean_core_host); the two distinct constructors of "
     "Bool are the inequality of the unshared ends."),
    ("DER-103", "derives",
     "imports NineReadings and uses Setting, the readings W, A and D, D_iff_ne and the fixture "
     "d2Bare: the rebuilt, unshared-ends and half-occurrence settings are Settings and the "
     "statements are about reading A"),
    ("DER-102", "derives",
     "imports PointedInitiality and uses PtdRel and Hom: the independence of the pointing is "
     "stated as the absence of a morphism between two pointed relations"),
]

ADV1 = {
    "soundness": (
        "Verified across 41 Lean theorems in WitnessedDifference.PointingFloor; 29 report no axioms and 12 report propext only (fixtures on Fin 2 and Fin 3); the allowed set of the module is propext alone. The general "
        "statements quantify over every carrier, relation, quiver and partner map. Checked "
        "before registration: 37 statement mutants fail to compile and each mutated statement "
        "is refuted inside the mutant by a named counterexample. The statements were compiled "
        "in the check file before; no independent review of this module has been run."),
    "prose_vs_code": (
        "Node statement follows the module docstring. Against the check file: sections A, B "
        "and E and one located-relation lemma are left there; the predicate O is renamed "
        "OneWay and is not a reading of DER-103; docs/wdp_pointing_floor.md lists every "
        "statement with the axioms the receipt reports."),
    "boundaries_assumptions": (
        "Admissions and chosen conditions: S0_lean_core_host with Bool; carrier, ordered pair "
        "and a != b as parameters and hypotheses; a sort of occurrences with one term. Not "
        "carried or left open: any minimum; two-ness as derived; the pointing as data; "
        "irreflexivity without a readout; the Bool-valued relation."),
    "missing_unit": (
        "Unit: (1) The unshared-ends setting against DER-102 as an object with its unique map "
        "from the two-point witness; (2) the independence of the pointing on a carrier with "
        "an automorphism exchanging two edges, where a morphism exists."),
    "missing_integration": (
        "Integration: Seam test connecting DER-103 and DER-102 to " + NID + " on the readings "
        "of the unshared-ends setting, and to DER-330 on the three-point refusal of a free "
        "involution."),
    "missing_e2e": (
        "End-to-End: Receipt regeneration plus DAG validation run covering "
        "docs/wdp_pointing_floor_verification.json."),
    "missing_mutation": (
        "Mutation: Extend the 37 statement mutants in tests/test_pointing_floor_mutations.py "
        "with mutants of the Setting fields of the three settings defined here."),
}

ADV2 = {
    "id": NID,
    "code": CODE,
    "layer": LAYER,
    "bucket": "DERIVED",
    "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
    "title": TITLE,
    "current_coverage": {
        "lean_theorems_count": 41,
        "python_checks": PY_CHECKS,
        "standalone_python_mechanization": False,
        "meta_validation_only": False,
        "incoming_edge_count": len(EDGES),
        "outgoing_edge_count": 0,
    },
    "missing_unit_tests": [
        "Unit tests of the least relation on carriers of size four.",
        "Boundary unit tests of the quiver statements on the quiver with no occurrence.",
    ],
    "missing_integration_tests": [
        "Upstream integration tests from DER-103 and DER-102.",
        "Receipt integration tests on docs/wdp_pointing_floor_verification.json.",
        "Admission integration tests for S0_lean_core_host.",
    ],
    "missing_end_to_end_tests": [
        "End-to-end receipt regeneration and verification.",
        "Full mutation suite execution via tests/test_pointing_floor_mutations.py.",
    ],
    "missing_mutation_tests": [
        "Hypothesis removal tests on the statements with a != b as a hypothesis.",
        "Lean theorem removal tests on WitnessedDifference.PointingFloor.",
    ],
}


def dag_counts(data):
    return {
        "nodes": len(data["nodes"]),
        "edges": len(data["edges"]),
        "admission": sum(1 for e in data["edges"] if e["kind"] == "requires_admission"),
        "derived": data["buckets"]["DERIVED"]["count"],
        "modules": len(data["lean_inventory"]),
        "theorems": sum(m["theorems_checked"] for m in data["lean_inventory"]),
        "wdp_files": len({m["source"] for m in data["lean_inventory"]
                          if m["source"].startswith("lean4/WitnessedDifference/")}),
    }


def register_dag():
    path = ROOT / "dag/derivation_dag.json"
    raw = path.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    before = dag_counts(data)
    receipt = json.loads((ROOT / RECEIPT).read_text(encoding="utf-8"))
    theorems = list(receipt["dependencies"].keys())
    if any(n["id"] == NID for n in data["nodes"]):
        print("dag: node already present, nothing appended")
        return None, None
    ids = {n["id"] for n in data["nodes"]}
    for src, _, _ in EDGES:
        assert src in ids, src
    assert not any(n["code"] == CODE for n in data["nodes"])
    data["nodes"].append({
        "id": NID,
        "code": CODE,
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "layer": LAYER,
        "title": TITLE,
        "statement": STATEMENT,
        "research_map_refs": ["N03", "N05"],
        "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
        "defines_admissions": [],
        "artifacts": {
            "lean_file": LEAN,
            "lean_module": MODULE,
            "receipt_json": RECEIPT,
            "lean_theorems": theorems,
            "python_checks": PY_CHECKS,
            "doc_refs": ["docs/research_map.md", DOC],
        },
    })
    for src, kind, note in EDGES:
        data["edges"].append({"from": src, "to": NID, "kind": kind, "note": note})
    data["lean_inventory"].append({
        "module": MODULE,
        "source": LEAN,
        "receipt": RECEIPT,
        "theorems_checked": receipt["theorems_checked"],
        "allowed_axioms": sorted(receipt["allowed_axioms"]),
    })
    data["buckets"]["DERIVED"]["count"] += 1
    out = (json.dumps(data, indent=2, ensure_ascii=False) + "\n").replace("\n", "\r\n")
    path.write_bytes(out.encode("utf-8"))
    after = dag_counts(data)
    print("dag: appended", NID, "with", len(EDGES), "edges and", len(theorems), "theorems")
    print("dag: before", before)
    print("dag: after ", after)
    return before, after


def py_literal(obj, indent=0):
    """Render a dict in the layout of scripts/wdp_adversarial_critiques.py."""
    pad = " " * indent
    if isinstance(obj, dict):
        lines = ["{"]
        for k, v in obj.items():
            lines.append(f"{pad}    {json.dumps(k)}: {py_literal(v, indent + 4)},")
        lines.append(pad + "}")
        return "\n".join(lines)
    if isinstance(obj, list):
        lines = ["["]
        for v in obj:
            lines.append(f"{pad}    {py_literal(v, indent + 4)},")
        lines.append(pad + "]")
        return "\n".join(lines)
    if isinstance(obj, bool):
        return "True" if obj else "False"
    if isinstance(obj, str):
        return json.dumps(obj, ensure_ascii=False)
    return repr(obj)


def register_critiques():
    path = ROOT / "scripts/wdp_adversarial_critiques.py"
    text = path.read_text(encoding="utf-8")
    if "_POINTING_FLOOR_ADV1" in text:
        print("critiques: block already present, nothing appended")
        return
    block = (
        "\n\n# Pointing floor (2026-11-11): one node, from the check file of the referee answer.\n"
        "_POINTING_FLOOR_ADV1 = " + py_literal({NID: ADV1}) + "\n\n"
        "_POINTING_FLOOR_ADV2 = " + py_literal({NID: ADV2}) + "\n"
        "ADV1_WDP_CRITIQUES.update(_POINTING_FLOOR_ADV1)\n"
        "ADV2_WDP_NODES.update(_POINTING_FLOOR_ADV2)\n"
    )
    assert text.endswith("\n")
    path.write_text(text + block, encoding="utf-8", newline="\n")
    print("critiques: appended block for", NID)


def register_workflow(modules_before):
    path = ROOT / ".github/workflows/verify-genesis.yml"
    text = path.read_text(encoding="utf-8")
    if "test_pointing_floor_mutations.py" in text:
        print("workflow: step already present, nothing changed")
        return
    m = re.search(r"assert len\(checker\.MODULES\) == (\d+), f\"Expected (\d+) registered modules",
                  text)
    assert m and m.group(1) == m.group(2), "module-count assert not found"
    old_n = int(m.group(1))
    old_assert = m.group(0)
    new_assert = old_assert.replace(str(old_n), str(old_n + 1))
    assert text.count(old_assert) == 1
    text = text.replace(old_assert, new_assert)
    anchor = ("          python3 -m unittest discover -s tests -p "
              "test_groupoid_coordinates_mutations.py -v\n"
              "      - name: Check Omega admission replay against WDP histories\n")
    assert text.count(anchor) == 1, "workflow anchor not found"
    step = (
        "          python3 -m unittest discover -s tests -p "
        "test_groupoid_coordinates_mutations.py -v\n"
        "      - name: Pointing floor statement mutations fail to compile; finite check\n"
        "        env:\n"
        "          OMEGA_TEST_LEAN_MUTATIONS: \"1\"\n"
        "        run: |\n"
        "          python3 -m unittest discover -s tests -p "
        "test_pointing_floor_mutations.py -v\n"
        "          python3 scripts/check_pointing_floor.py\n"
        "          python3 -m unittest discover -s tests -p "
        "test_check_pointing_floor.py -v\n"
        "      - name: Check Omega admission replay against WDP histories\n"
    )
    text = text.replace(anchor, step)
    path.write_text(text, encoding="utf-8", newline="\n")
    print("workflow: module count", old_n, "->", old_n + 1, "and one step added")


def bump_literals(before, after):
    """One pass over the six test files: each whole-number token that equals an old count is
    replaced by the new count. Old values that coincide stop the run. Read the diff of the
    six files afterwards: a literal that equals an old count by coincidence is replaced too."""
    audit = json.loads((ROOT / "dag/tripartite_correspondence_audit.json").read_text("utf-8"))
    perfected = audit["summary"]["perfected_count"]
    scripts = audit["summary"]["python_unique_check_scripts"]
    d_nodes = after["nodes"] - before["nodes"]
    d_edges = after["edges"] - before["edges"]
    d_adm = after["admission"] - before["admission"]
    d_thm = after["theorems"] - before["theorems"]
    new_scripts = len([p for p in PY_CHECKS if p != "scripts/check_primitive_difference.py"])
    pairs = [
        (before["nodes"], before["nodes"] + d_nodes, "nodes"),
        (before["edges"], before["edges"] + d_edges, "edges"),
        (before["edges"] + 1, before["edges"] + d_edges + 1, "edges + 1 (duplicate edge test)"),
        (before["admission"], before["admission"] + d_adm, "admission edges"),
        (before["admission"] - 1, before["admission"] + d_adm - 1, "admission edges - 1"),
        (before["derived"], before["derived"] + 1, "DERIVED"),
        (before["derived"] - 1, before["derived"], "DERIVED - 1 (bad bucket test)"),
        (before["modules"], before["modules"] + 1, "inventory modules"),
        (before["theorems"], before["theorems"] + d_thm, "inventory theorems"),
        (perfected, perfected + 1, "perfected nodes"),
        (scripts, scripts + new_scripts, "unique check scripts"),
        (before["wdp_files"], after["wdp_files"], "inventory files under WitnessedDifference"),
    ]
    olds = [p[0] for p in pairs]
    assert len(set(olds)) == len(olds), ("two counts share a value", sorted(olds))
    mapping = {str(o): str(n) for o, n, _ in pairs}
    for o, n, what in pairs:
        print(f"literals: {what}: {o} -> {n}")
    # A token after a hyphen is part of a node id such as DER-188 and is left alone.
    pattern = re.compile(r"(?<![\w.\-])(" + "|".join(sorted(mapping, key=len, reverse=True)) +
                         r")(?![\w.])")
    for rel in TEST_FILES:
        path = ROOT / rel
        raw = path.read_bytes()
        crlf = b"\r\n" in raw
        text = raw.decode("utf-8")
        new, n = pattern.subn(lambda mo: mapping[mo.group(1)], text)
        path.write_bytes(new.encode("utf-8"))
        print(f"literals: {rel}: {n} tokens replaced" + (" (CRLF file)" if crlf else ""))


def hygiene():
    sys.path.insert(0, str(ROOT / "scripts"))
    import validate_derivation_dag as v
    v.check_claim_hygiene_text(TITLE, "title")
    v.check_claim_hygiene_text(STATEMENT, "statement")
    for _, _, note in EDGES:
        v.check_claim_hygiene_text(note, "edge note")
    for val in ADV1.values():
        v.check_claim_hygiene_text(val, "adv1")
    for key in ("missing_unit_tests", "missing_integration_tests", "missing_end_to_end_tests",
                "missing_mutation_tests"):
        for val in ADV2[key]:
            v.check_claim_hygiene_text(val, "adv2")
    print("hygiene: clean")


if __name__ == "__main__":
    hygiene()
    before, after = register_dag()
    register_critiques()
    if before is not None:
        register_workflow(before["modules"])
        bump_literals(before, after)
