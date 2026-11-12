#!/usr/bin/env python3
"""Append-only registration of the morphism classes node (DER-332). Re-runnable: each step
checks first. The lakefile root and the checker tables were added by hand before this script.

Usage: python3 morphism_register.py <repo root> [node id]
Then run the two generators and restore CRLF on the three audit files.

Count literals in the six test files are updated by key, not by value: a number is replaced
only on a line that also matches the pattern naming what the number counts (KEYED below).
A line that carries an old count and matches no pattern stops the run before anything is
written, and so does a pattern that matches nowhere.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve()
NID = sys.argv[2] if len(sys.argv) > 2 else "DER-332"
MODULE = "WitnessedDifference.MorphismClasses"
LEAN = "lean4/WitnessedDifference/MorphismClasses.lean"
RECEIPT = "docs/wdp_morphism_classes_verification.json"
DOC = "docs/wdp_morphism_classes.md"
CODE = "L57-MORPHISM-CLASSES-INITIALITY-OVER-32-CLASSES"
LAYER = "1_PRE_SEAL_MARK_AND_TORSOR"
TITLE = ("Morphism Classes and Initiality: Which of 32 Classes of Maps Leave a Two-Element "
         "Pointed Candidate with Exactly One Map into Every Object")
PY_CHECKS = [
    "scripts/check_primitive_difference.py",
    "scripts/check_morphism_classes.py",
    "tests/test_check_morphism_classes.py",
    "tests/test_morphism_classes_mutations.py",
]
TEST_FILES = [
    "tests/test_derivation_dag.py", "tests/test_adversarial_dag_stress.py",
    "tests/test_dag_mutations.py", "tests/test_e2e_wdp_suite.py",
    "tests/test_test_gap_catalog.py", "tests/test_tripartite_correspondence_audit.py",
]

STATEMENT = (
    "In lean4/WitnessedDifference/MorphismClasses.lean (a core-only reconstruction of 19L57G1 "
    "at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, file "
    "research/s9_obligations/lean/S9Obligations/MorphismClasses.lean, claim registry unit "
    "L57-research-18; formal distinctions only, none an operational specification or a "
    "performed witnessing). Declared setting, supplied and not derived: candidates are "
    "pointed relations on Bool with an asserted pair; objects of the primary class are "
    "carriers with a relation, two points and the pair asserted, with no irreflexivity and "
    "equal points allowed, and objects of the secondary class are those with an irreflexive "
    "relation; a class of maps is a subset of the menu P (points preserved), E (edges "
    "preserved), NE (non-edges preserved, in the not-to-not form), I (injective), S "
    "(surjective); a candidate is initial for a class when every object, on every carrier, "
    "has exactly one map of the class from it. Result over the 32 classes: over the primary "
    "object class a class leaves some candidate initial exactly when it contains P, contains "
    "neither I nor S, and does not contain both E and NE, that is, exactly for {P}, {P,E} and "
    "{P,NE} (admits_primary_iff, admits_primary_exactly); over the secondary object class "
    "exactly when it contains P, does not contain S and does not contain both E and NE, that "
    "is, for those three and the same with I added (admits_secondary_iff, "
    "admits_secondary_exactly). Per class over the primary object class: for {P} a candidate "
    "is initial exactly when its two points differ (initial_P_iff); for {P,E} exactly when "
    "they differ and it asserts only its designated pair (initial_P_E_iff); for {P,NE} with a "
    "decidable candidate exactly when they differ and it asserts every pair "
    "(initial_P_NE_iff); for {P,E,NE} never (not_initial_P_E_NE). Countermodel objects: the "
    "one-point object with a loop against I and against NE with a non-edge "
    "(no_injection_into_point, non_edge_not_into_point), three points against S "
    "(no_surjection_onto_three, no_surjection_onto_three_irrefl), two disjoint copies of the "
    "candidate against classes without P (two_copies_not_unique, "
    "two_irrefl_copies_not_unique), and D2 and S2 against each other "
    "(S2_not_P_E_into_D2, D2_not_P_NE_into_S2, extra_edge_not_into_D2). Over irreflexive "
    "objects a point-preserving map out of a candidate pointed at two distinct points is "
    "injective (pointed_map_injective_of_irrefl). Overlap with DER-102, stated: "
    "D2_initial_P_E is d2_initial and S2_not_P_E_into_D2 is s2_no_hom_to_d2 of "
    "PointedInitiality, restated in the unbundled form the classification needs. Scope: the "
    "declared menu, the two declared object classes and candidates on Bool; nothing is said "
    "about other conditions, other object classes or other candidate carriers; for {P} the "
    "initial candidate is not unique; no cost measure occurs. Admissions: S0_lean_core_host; "
    "the candidates, the menu and the object classes are declared parameters of the "
    "statements. Not carried: the bounded table of the source over objects of carrier at "
    "most 4; a derivation of the pointing, of the pair or of the two-element carrier."
)

EDGES = [
    ("OWE-01", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("DER-102", "derives",
     "imports PointedInitiality and uses its candidates D2 and S2 and its predicate Irrefl; "
     "two cells restate d2_initial and s2_no_hom_to_d2 in the unbundled form of the menu, and "
     "the conditions NE, I, S, the irreflexive object class and the classification over 32 "
     "classes are added"),
]

ADV1 = {
    "soundness": (
        "Verified across 34 Lean theorems in WitnessedDifference.MorphismClasses; 25 report no "
        "axioms, 8 report propext and Quot.sound, and 1 reports Quot.sound alone. The classification statements quantify "
        "over every class, every candidate relation on Bool and every object on every "
        "carrier. Checked before registration: 30 statement mutants fail to compile and each "
        "mutated statement is refuted inside the mutant by a named counterexample. A "
        "reconstruction of legacy statements that had Lean proofs at the source revision; no "
        "independent review of this file has been run."),
    "prose_vs_code": (
        "Node statement follows the module docstring. Against the source file: the legacy "
        "library import is replaced by PointedInitiality, two cited cells are established "
        "directly, three statements lose a hypothesis the direct proof does not use, and the "
        "docstrings no longer refer to the bounded table; docs/wdp_morphism_classes.md lists "
        "the differences and the axioms the receipt reports."),
    "boundaries_assumptions": (
        "Admissions and declared parameters: S0_lean_core_host; candidates on Bool with an "
        "asserted pair; the menu of five conditions; the two object classes; decidability of "
        "the candidate in one direction of one statement. Not carried or left open: other "
        "conditions on maps, other object classes, candidates on other carriers, the bounded "
        "table of the source."),
    "missing_unit": (
        "Unit: (1) The per-class characterisations over the secondary object class as "
        "equivalences, which the source states only as positive cells; (2) the same "
        "classification for candidates on a three-point carrier."),
    "missing_integration": (
        "Integration: Seam test connecting DER-102 to " + NID + " that derives "
        "D2_initial_P_E from d2_initial through the bundled morphisms, and a seam to DER-331 "
        "on the least relation as the {P,E} candidate."),
    "missing_e2e": (
        "End-to-End: Receipt regeneration plus DAG validation run covering "
        "docs/wdp_morphism_classes_verification.json."),
    "missing_mutation": (
        "Mutation: Extend the 30 statement mutants in tests/test_morphism_classes_mutations.py "
        "with mutants of MClass.Cond and of InitialSecondary, which need hand-built "
        "initiality proofs as witnesses."),
}

ADV2 = {
    "id": NID,
    "code": CODE,
    "layer": LAYER,
    "bucket": "DERIVED",
    "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
    "title": TITLE,
    "current_coverage": {
        "lean_theorems_count": 34,
        "python_checks": PY_CHECKS,
        "standalone_python_mechanization": False,
        "meta_validation_only": False,
        "incoming_edge_count": len(EDGES),
        "outgoing_edge_count": 0,
    },
    "missing_unit_tests": [
        "Unit tests of the five conditions on single maps at carrier size four.",
        "Boundary unit tests of the candidates pointed twice at one point.",
    ],
    "missing_integration_tests": [
        "Upstream integration tests from DER-102.",
        "Receipt integration tests on docs/wdp_morphism_classes_verification.json.",
        "Admission integration tests for S0_lean_core_host.",
    ],
    "missing_end_to_end_tests": [
        "End-to-end receipt regeneration and verification.",
        "Full mutation suite execution via tests/test_morphism_classes_mutations.py.",
    ],
    "missing_mutation_tests": [
        "Definition mutants of the class conditions with hand-built witnesses.",
        "Lean theorem removal tests on WitnessedDifference.MorphismClasses.",
    ],
}

# What a count means -> the line patterns on which that count may be replaced.
KEYED = {
    "nodes": [r"total_nodes", r"len\(order\)", r"len\(seen\)", r"len\(dag_ids\)",
              r"len\(dag_node_ids\)", r"len\(catalog_node_ids\)", r"total_nodes_audited",
              r"calc_perfected \+ calc_cond \+ calc_non_perf"],
    "edges": [r"total_edges", r'len\(self\.dag\["edges"\]\)'],
    "edges_plus_1": [r"len\(dups\)"],
    "admission": [r"requires_admission_edges", r"len\(adm_edges\)", r"admission edges exist"],
    "admission_minus_1": [r"len\(dropped\)"],
    "derived": [r'"DERIVED": ', r"DERIVED: declared=999, actual=",
                r'assertNotEqual\(bad_buckets\["DERIVED"\]'],
    "derived_minus_1": [r'bad_buckets = \{"DERIVED": '],
    "modules": [r"lean_modules_verified", r'len\(self\.dag\["lean_inventory"\]\)',
                r"lean_formalized_total_modules"],
    "theorems": [r"total_lean_theorems", r"total_thms", r"lean_formalized_total_theorems",
                 r"assertEqual\(total, ", r"assertNotEqual\(total \+ 1, "],
    "perfected": [r"perfected_count", r"len\(perfected\)"],
    "scripts": [r"python_unique_check_scripts"],
    "wdp_files": [r"len\(wdp_lean_files\)"],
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
    if "_MORPHISM_CLASSES_ADV1" in text:
        print("critiques: block already present, nothing appended")
        return
    block = (
        "\n\n# 19L57G1 S9.2 morphism classes (2026-11-11): one node, reconstruction.\n"
        "_MORPHISM_CLASSES_ADV1 = " + py_literal({NID: ADV1}) + "\n\n"
        "_MORPHISM_CLASSES_ADV2 = " + py_literal({NID: ADV2}) + "\n"
        "ADV1_WDP_CRITIQUES.update(_MORPHISM_CLASSES_ADV1)\n"
        "ADV2_WDP_NODES.update(_MORPHISM_CLASSES_ADV2)\n"
    )
    assert text.endswith("\n")
    path.write_text(text + block, encoding="utf-8", newline="\n")
    print("critiques: appended block for", NID)


def register_workflow(modules_before):
    path = ROOT / ".github/workflows/verify-genesis.yml"
    text = path.read_text(encoding="utf-8")
    if "test_morphism_classes_mutations.py" in text:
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
              "test_check_pointing_floor.py -v\n"
              "      - name: Check Omega admission replay against WDP histories\n")
    assert text.count(anchor) == 1, "workflow anchor not found"
    step = (
        "          python3 -m unittest discover -s tests -p "
        "test_check_pointing_floor.py -v\n"
        "      - name: Morphism classes statement mutations fail to compile; finite check\n"
        "        env:\n"
        "          OMEGA_TEST_LEAN_MUTATIONS: \"1\"\n"
        "        run: |\n"
        "          python3 -m unittest discover -s tests -p "
        "test_morphism_classes_mutations.py -v\n"
        "          python3 scripts/check_morphism_classes.py\n"
        "          python3 -m unittest discover -s tests -p "
        "test_check_morphism_classes.py -v\n"
        "      - name: Check Omega admission replay against WDP histories\n"
    )
    text = text.replace(anchor, step)
    path.write_text(text, encoding="utf-8", newline="\n")
    print("workflow: module count", old_n, "->", old_n + 1, "and one step added")


def keyed_literals(before, after):
    """Replace each old count by its new value only on lines that name what it counts."""
    audit = json.loads((ROOT / "dag/tripartite_correspondence_audit.json").read_text("utf-8"))
    perfected = audit["summary"]["perfected_count"]
    scripts = audit["summary"]["python_unique_check_scripts"]
    new_scripts = len([p for p in PY_CHECKS if p != "scripts/check_primitive_difference.py"])
    values = {
        "nodes": (before["nodes"], after["nodes"]),
        "edges": (before["edges"], after["edges"]),
        "edges_plus_1": (before["edges"] + 1, after["edges"] + 1),
        "admission": (before["admission"], after["admission"]),
        "admission_minus_1": (before["admission"] - 1, after["admission"] - 1),
        "derived": (before["derived"], after["derived"]),
        "derived_minus_1": (before["derived"] - 1, after["derived"] - 1),
        "modules": (before["modules"], after["modules"]),
        "theorems": (before["theorems"], after["theorems"]),
        "perfected": (perfected, perfected + 1),
        "scripts": (scripts, scripts + new_scripts),
        "wdp_files": (before["wdp_files"], after["wdp_files"]),
    }
    token = lambda n: re.compile(r"(?<![\w.\-])" + str(n) + r"(?![\w.])")
    planned, used, problems = {}, set(), []
    for rel in TEST_FILES:
        raw = (ROOT / rel).read_bytes().decode("utf-8")
        lines = raw.split("\n")
        for i, line in enumerate(lines):
            new_line = line
            for key, (old, new) in values.items():
                if not token(old).search(line):
                    continue
                hits = [p for p in KEYED[key] if re.search(p, line)]
                if hits:
                    used.update((key, p) for p in hits)
                    new_line = token(old).sub(str(new), new_line)
            # an old count on a line that no pattern of its own key covers
            for key, (old, new) in values.items():
                if token(old).search(new_line) and not any(
                        re.search(p, line) for p in KEYED[key]) and not any(
                        token(old).search(str(v[1])) for v in values.values()):
                    problems.append(f"{rel}:{i + 1}: {old} ({key}) on an unkeyed line: "
                                    + line.strip()[:100])
            lines[i] = new_line
        planned[rel] = "\n".join(lines)
    unused = [(k, p) for k, ps in KEYED.items() for p in ps if (k, p) not in used]
    for k, p in unused:
        problems.append(f"pattern never matched: {k}: {p}")
    if problems:
        raise SystemExit("keyed literal update refused:\n  " + "\n  ".join(problems))
    for key, (old, new) in values.items():
        print(f"literals: {key}: {old} -> {new}")
    for rel, text in planned.items():
        (ROOT / rel).write_bytes(text.encode("utf-8"))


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
        keyed_literals(before, after)
