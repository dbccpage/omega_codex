#!/usr/bin/env python3
"""Append-only registration of the node for lean4/WitnessedDifference/Beginning.lean.

Record of what was run for DER-333, not a template. Each step checks first and is skipped
when its change is already present. The lakefile root, the two checker tables, the Lean
receipt, the finite check, the mutation suite and the doc page were made by hand before this
script.

Order of the run, in the repo root:
    python3 research/cosmos_beginning/slice/beginning_register.py . register
    git commit                      (the Lean source, its receipt and the mutation suite must be
                                     committed before the gated receipt is recorded)
    python3 scripts/gated_execution.py record tests/test_beginning_mutations.py
    python3 scripts/generate_tripartite_correspondence_audit.py
    python3 scripts/generate_test_gap_catalog.py
    (restore CRLF on dag/tripartite_correspondence_audit.md and dag/test_gap_catalog.*)
    python3 research/cosmos_beginning/slice/beginning_register.py . literals
    git commit
The audit counts a node with a gated suite as perfected only when the gated receipt is
current, so the audits and the literals come after the receipt.

`register` appends the node, three edges and the inventory entry, updates the count sentences
of dag/README.md and of claim_hygiene_scope, appends the critique block and adds the workflow
step. `literals` updates the count literals of six test files by key: a number is replaced
only where the line names the count it belongs to, and the number found there must equal the
count before this slice. The pointing-floor script replaced every token equal to an old
count; this one does not.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve()
PHASE = sys.argv[2]
NID = sys.argv[3] if len(sys.argv) > 3 else "DER-333"
MODULE = "WitnessedDifference.Beginning"
LEAN = "lean4/WitnessedDifference/Beginning.lean"
RECEIPT = "docs/wdp_beginning_verification.json"
DOC = "docs/wdp_beginning.md"
CODE = "WIR-BEGINNING-ONE-OCCURRENCE-UNGLUED-ENDS"
LAYER = "1_PRE_SEAL_MARK_AND_TORSOR"
TITLE = ("The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality "
         "in the Class of DER-102, and What Its Bill Leaves Open")
PY_CHECKS = [
    "scripts/check_primitive_difference.py",
    "scripts/check_beginning.py",
    "tests/test_check_beginning.py",
    "tests/test_beginning_mutations.py",
    "tests/test_first_50_steps_note.py",
]
N_THEOREMS = 35
N_MUTANTS = 45

STATEMENT = (
    "In lean4/WitnessedDifference/Beginning.lean (the statements of "
    "research/cosmos_beginning/CosmosBeginningChecks.lean, the check file of the note "
    "research/cosmos_beginning/FIRST_50_STEPS.md of 2026-11-11, taken over with their proofs, "
    "with the definitions qRel, endS, endT and glue of DER-331 not restated and six controls "
    "added; formal distinctions only, none an operational specification or a performed "
    "witnessing; a token is a term of a supplied sort, and that something occurred is not "
    "stated; 'beginning' names the first position in an order of dependence, not a moment). "
    "(1) Support. For a quiver (a sort of occurrences with two end maps into a sort of "
    "places), a place that is the end of no occurrence is related to nothing, and related "
    "places are ends (unoccupied_unrelated, related_are_ends); a place is an end exactly when "
    "the gluing map reaches it (isEnd_iff_glue, supported_iff_glue_onto); the ends modulo "
    "'glued to the same place' map injectively to the places, and onto them exactly when "
    "every place is an end (ofEnds_injective, ofEnds_onto_iff_supported); support can fail "
    "(support_can_fail). (2) Re-housing. Along an injective map of places the quiver relation "
    "between images is the relation between originals, irreflexivity holds of the one exactly "
    "when it holds of the other, a place outside the image is no end, and support is kept "
    "exactly when the map reaches every place (rehouse_rel, rehouse_irrefl, rehouse_outside, "
    "rehouse_supported_iff); a map that sends the two ends of one occurrence to one place "
    "makes a loop there, so the injectivity is used (merge_makes_loop, "
    "collapse_not_rehousing). (3) The one-occurrence object. With unglued ends the gluing is "
    "the identity, every place is an end and no pair is related both ways, for every "
    "occurrence sort (own_ends_glue_id, own_ends_supported, own_ends_asymm). The pointed "
    "relation oneOcc on Unit x Bool, pointed at the two ends of the one token, has exactly "
    "one morphism into every pointed witnessed relation in the class of DER-102 "
    "(oneOcc_initial); its points differ and its relation holds from the first to the second "
    "and nowhere else (oneOcc_ne, oneOcc_edge_iff); it is isomorphic to d2 of DER-102 by "
    "mutually inverse morphisms (oneOcc_iso_d2). With two occurrences there are two distinct "
    "morphisms into s2, so uniqueness fails (twoOccA_ne_twoOccB, twoOcc_not_initial). (4) The "
    "bill. Forced bill fact is defined as: the fact holds in every model of the bill; one "
    "model of the bill in which the fact fails refutes it (not_forced_of_model). With the "
    "bill 'the relation of a pointed witnessed relation is irreflexive', oneOcc is a model "
    "without a third place and without a second edge (oneOcc_bill, oneOcc_no_third, "
    "oneOcc_no_second_edge), so neither is Forced (third_not_forced, "
    "second_edge_not_forced); s2 and a three-point object are models that have them, so "
    "neither is excluded (bill_leaves_open); the bill does give that the designated points "
    "differ and that every morphism from oneOcc into a model is injective (ne_forced, "
    "beginning_embeds). (5) A supplied step. If a relation on states strictly raises a Nat "
    "count, it has no loop and relates no pair both ways, and the pointed relation on the two "
    "states of one step is a model of the bill into which every morphism from oneOcc is "
    "injective (step_oneway, step_carries_beginning); the hypothesis is satisfiable and its "
    "strictness is used (succ_step_raises, loop_step_not_oneway). Admissions: "
    "S0_lean_core_host, including Bool, Unit, Prod, Option, Quot, Nat and Fin; the occurrence "
    "sort with one term is here Unit with its term, and the unglued-ends representation "
    "Oc x Bool is the chosen definition of DER-331; injectivity of a re-housing map, a step "
    "relation and a count that it strictly raises enter as hypotheses. Not claimed: any "
    "minimum (no comparison class or cost measure is fixed under which the bill is least; "
    "initiality is stated in the class of DER-102 only); a derivation of two-ness (the "
    "inequality used is false != true of the host); an occurrence from inside; an "
    "operational specification or a performed witnessing; that a step exists or must happen; "
    "a ranking of the symmetric pair against the one-way pair (no class of maps other than "
    "that of DER-102 is in this node); the statements of item 4 over quivers with the "
    "unglued-ends condition."
)

EDGES = [
    ("OWE-01", "requires_admission",
     "Lean 4.33 core is the host logic (S0_lean_core_host); the two distinct constructors of "
     "Bool are the two unglued ends, and Unit, Prod, Option, Quot, Nat and Fin are used as "
     "host types."),
    ("DER-102", "derives",
     "uses, through the import of PointingFloor, PtdRel, Hom, Initial, comp, idH, d2, s2 and "
     "wideObj of PointedInitiality and its statements d2_initial, initial_unique, "
     "initial_a_ne_b, initial_edge_iff and wideObj_irrefl: the one-occurrence object is stated "
     "to be initial in that class and isomorphic to d2"),
    ("DER-331", "derives",
     "imports PointingFloor and uses qRel, endS, endT, glue, quiver_token, quiver_irrefl_iff "
     "and own_ends_noloop: support, re-housing and the one-occurrence object are stated for "
     "the quiver relation and the unglued-ends representation defined there"),
]

ADV1 = {
    "soundness": (
        f"Verified across {N_THEOREMS} Lean theorems in WitnessedDifference.Beginning; 27 "
        "report no axioms, 7 report Quot.sound only and 1 reports propext and Quot.sound; the "
        "allowed set of the module is propext and Quot.sound. The support, re-housing and "
        "step statements quantify over every quiver, every injective map and every step "
        "relation with a strictly raised count; the object and bill statements are about the "
        f"fixed objects oneOcc, twoOcc, d2, s2 and one three-point object. Checked before "
        f"registration: {N_MUTANTS} statement mutants fail to compile, every statement has at "
        "least one, and each mutated statement is refuted inside the mutant by a named "
        "counterexample. No independent review of this module has been run."),
    "prose_vs_code": (
        "Node statement follows the module docstring. Against the check file: the four "
        "definitions of DER-331 are imported and not restated, one statement is left out as a "
        "restatement of DER-331, one is carried for every occurrence sort under another name, "
        "and six controls are added; docs/wdp_beginning.md lists every statement with the "
        "axioms the receipt reports. The reading order of the 50 steps in "
        "research/cosmos_beginning/FIRST_50_STEPS.md is a note and is not a statement of this "
        "node."),
    "boundaries_assumptions": (
        "Admissions and chosen conditions: S0_lean_core_host with Bool, Unit, Prod, Option, "
        "Quot, Nat and Fin; an occurrence sort with one term; the unglued-ends representation "
        "of DER-331; injectivity of a re-housing map, a step relation and a strictly raised "
        "count as hypotheses. Not carried or left open: any minimum; two-ness as derived; an "
        "occurrence from inside; that a step exists; initiality under a class of maps other "
        "than that of DER-102; the bill statements over quivers."),
    "missing_unit": (
        "Unit: (1) The statements of item 4 over quivers with the unglued-ends condition "
        "where the node states them over pointed relations; (2) support and re-housing for a "
        "quiver with no occurrence, where every place is unoccupied."),
    "missing_integration": (
        "Integration: Seam test connecting DER-102 and DER-331 to " + NID + " on the "
        "isomorphism of oneOcc with d2, and to DER-18 on the no-return law, which step_oneway "
        "restates for a bare count without importing it."),
    "missing_e2e": (
        "End-to-End: Receipt regeneration plus DAG validation run covering "
        "docs/wdp_beginning_verification.json."),
    "missing_mutation": (
        f"Mutation: Extend the {N_MUTANTS} statement mutants in "
        "tests/test_beginning_mutations.py with mutants of the definitions IsEnd, Supported, "
        "beginningBill, HasThird and HasSecondEdge."),
}

ADV2 = {
    "id": NID,
    "code": CODE,
    "layer": LAYER,
    "bucket": "DERIVED",
    "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
    "title": TITLE,
    "current_coverage": {
        "lean_theorems_count": N_THEOREMS,
        "python_checks": PY_CHECKS,
        "standalone_python_mechanization": False,
        "meta_validation_only": False,
        "incoming_edge_count": len(EDGES),
        "outgoing_edge_count": 0,
    },
    "missing_unit_tests": [
        "Unit tests of support and re-housing on quivers with four places.",
        "Boundary unit tests of the support statements on the quiver with no occurrence.",
    ],
    "missing_integration_tests": [
        "Upstream integration tests from DER-102 and DER-331.",
        "Receipt integration tests on docs/wdp_beginning_verification.json.",
        "Admission integration tests for S0_lean_core_host.",
    ],
    "missing_end_to_end_tests": [
        "End-to-end receipt regeneration and verification.",
        "Full mutation suite execution via tests/test_beginning_mutations.py.",
    ],
    "missing_mutation_tests": [
        "Definition mutants of IsEnd, Supported, beginningBill, HasThird and HasSecondEdge.",
        "Lean theorem removal tests on WitnessedDifference.Beginning.",
    ],
}


def dag_counts(data):
    return {
        "nodes": len(data["nodes"]),
        "edges": len(data["edges"]),
        "admission": sum(1 for e in data["edges"] if e["kind"] == "requires_admission"),
        "derived": data["buckets"]["DERIVED"]["count"],
        "der": sum(1 for n in data["nodes"] if n["id"].startswith("DER-")),
        "tfq": sum(1 for n in data["nodes"] if n["id"].startswith("TFQ-")),
        "owed": data["buckets"]["OWED"]["count"],
        "imagined": data["buckets"]["IMAGINED"]["count"],
        "modules": len(data["lean_inventory"]),
        "theorems": sum(m["theorems_checked"] for m in data["lean_inventory"]),
        "wdp_files": len({m["source"] for m in data["lean_inventory"]
                          if m["source"].startswith("lean4/WitnessedDifference/")}),
    }


def before_counts(data):
    """Counts of the DAG without this node, read from a DAG that may already hold it."""
    if not any(n["id"] == NID for n in data["nodes"]):
        return dag_counts(data)
    stripped = json.loads(json.dumps(data))
    stripped["nodes"] = [n for n in stripped["nodes"] if n["id"] != NID]
    stripped["edges"] = [e for e in stripped["edges"] if NID not in (e["from"], e["to"])]
    stripped["lean_inventory"] = [m for m in stripped["lean_inventory"] if m["module"] != MODULE]
    stripped["buckets"]["DERIVED"]["count"] -= 1
    return dag_counts(stripped)


def replace_once(text, old, new, what):
    assert text.count(old) == 1, (what, "expected exactly one occurrence", old)
    return text.replace(old, new)


def register_dag():
    path = ROOT / "dag/derivation_dag.json"
    raw = path.read_bytes()
    crlf = b"\r\n" in raw
    data = json.loads(raw.decode("utf-8"))
    before = dag_counts(data)
    receipt = json.loads((ROOT / RECEIPT).read_text(encoding="utf-8"))
    theorems = list(receipt["dependencies"].keys())
    assert receipt["theorems_checked"] == len(theorems) == N_THEOREMS
    if any(n["id"] == NID for n in data["nodes"]):
        print("dag: node already present, nothing appended")
        return None, None
    ids = {n["id"] for n in data["nodes"]}
    for src, _, _ in EDGES:
        assert src in ids, src
    assert not any(n["code"] == CODE for n in data["nodes"])
    assert not any(m["module"] == MODULE for m in data["lean_inventory"])
    data["nodes"].append({
        "id": NID,
        "code": CODE,
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "layer": LAYER,
        "title": TITLE,
        "statement": STATEMENT,
        "research_map_refs": ["N03", "N04"],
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
    after = dag_counts(data)
    b, a = before, after
    scope = data["claim_hygiene_scope"]
    scope["supports"] = replace_once(
        scope["supports"],
        f"separating {b['derived']} derived results (checked by {b['theorems']} constructive "
        f"Lean 4.33.0 theorems across {b['modules']} modules",
        f"separating {a['derived']} derived results (checked by {a['theorems']} constructive "
        f"Lean 4.33.0 theorems across {a['modules']} modules", "scope.supports")
    scope["narrowest_defensible_claim"] = replace_once(
        scope["narrowest_defensible_claim"],
        f"Every node in the {b['nodes']}-node derivation DAG is explicitly typed as DERIVED "
        f"({b['derived']}), OWED ({b['owed']}), or IMAGINED ({b['imagined']}), all "
        f"{b['theorems']} theorems across {b['modules']} Lean modules",
        f"Every node in the {a['nodes']}-node derivation DAG is explicitly typed as DERIVED "
        f"({a['derived']}), OWED ({a['owed']}), or IMAGINED ({a['imagined']}), all "
        f"{a['theorems']} theorems across {a['modules']} Lean modules", "scope.narrowest")
    out = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    if crlf:
        out = out.replace("\n", "\r\n")
    path.write_bytes(out.encode("utf-8"))
    print("dag: appended", NID, "with", len(EDGES), "edges and", len(theorems), "theorems")
    print("dag: before", before)
    print("dag: after ", after)
    return before, after


def register_readme(b, a):
    path = ROOT / "dag/README.md"
    raw = path.read_bytes()
    crlf = b"\r\n" in raw
    text = raw.decode("utf-8").replace("\r\n", "\n")
    if f"and {NID} (the beginning" in text:
        print("readme: counts already updated")
        return
    pairs = [
        (f"**`DERIVED` ({b['derived']} nodes: {b['der']} `DER-*` and {b['tfq']} `TFQ-*`)**",
         f"**`DERIVED` ({a['derived']} nodes: {a['der']} `DER-*` and {a['tfq']} `TFQ-*`)**",
         "bucket line"),
        (f"(`lean4/`, {b['theorems']} theorems across {b['modules']} modules with SHA-256",
         f"(`lean4/`, {a['theorems']} theorems across {a['modules']} modules with SHA-256",
         "bucket line theorems"),
        (f" and DER-331 (pointing floor, 41 theorems): {b['nodes']} nodes ({b['derived']} "
         f"`DERIVED`, {b['owed']} `OWED`, {b['imagined']} `IMAGINED`), {b['edges']} edges "
         f"({b['admission']} `requires_admission`), and a `lean_inventory` of {b['modules']} "
         f"modules with {b['theorems']} theorems.",
         f", DER-331 (pointing floor, 41 theorems) and {NID} (the beginning, {N_THEOREMS} "
         f"theorems): {a['nodes']} nodes ({a['derived']} `DERIVED`, {a['owed']} `OWED`, "
         f"{a['imagined']} `IMAGINED`), {a['edges']} edges ({a['admission']} "
         f"`requires_admission`), and a `lean_inventory` of {a['modules']} modules with "
         f"{a['theorems']} theorems.", "recomputed sentence"),
        (f"theorem-count parity across all {b['modules']} Lean modules (`{b['theorems']}` "
         "total theorems)",
         f"theorem-count parity across all {a['modules']} Lean modules (`{a['theorems']}` "
         "total theorems)", "parity line"),
        (f"over all {b['nodes']} nodes and {b['edges']} directed edges ({b['admission']} "
         "`requires_admission` edges)",
         f"over all {a['nodes']} nodes and {a['edges']} directed edges ({a['admission']} "
         "`requires_admission` edges)", "acyclicity line"),
    ]
    for old, new, what in pairs:
        text = replace_once(text, old, new, "readme " + what)
    if crlf:
        text = text.replace("\n", "\r\n")
    path.write_bytes(text.encode("utf-8"))
    print("readme:", len(pairs), "count phrases updated")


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
    if "_BEGINNING_ADV1" in text:
        print("critiques: block already present, nothing appended")
        return
    block = (
        "\n\n# The beginning (2026-11-11): one node, from the check file of the 50-step note.\n"
        "_BEGINNING_ADV1 = " + py_literal({NID: ADV1}) + "\n\n"
        "_BEGINNING_ADV2 = " + py_literal({NID: ADV2}) + "\n"
        "ADV1_WDP_CRITIQUES.update(_BEGINNING_ADV1)\n"
        "ADV2_WDP_NODES.update(_BEGINNING_ADV2)\n"
    )
    assert text.endswith("\n")
    path.write_text(text + block, encoding="utf-8", newline="\n")
    print("critiques: appended block for", NID)


def register_workflow():
    path = ROOT / ".github/workflows/verify-genesis.yml"
    text = path.read_text(encoding="utf-8")
    if "test_beginning_mutations.py" in text:
        print("workflow: step already present, nothing changed")
        return
    m = re.search(r"assert len\(checker\.MODULES\) == (\d+), f\"Expected (\d+) registered modules",
                  text)
    assert m and m.group(1) == m.group(2), "module-count assert not found"
    old_n = int(m.group(1))
    old_assert = m.group(0)
    new_assert = old_assert.replace(str(old_n), str(old_n + 1))
    text = replace_once(text, old_assert, new_assert, "workflow assert")
    anchor = ("          python3 -m unittest discover -s tests -p "
              "test_check_pointing_floor.py -v\n"
              "      - name: Check Omega admission replay against WDP histories\n")
    step = (
        "          python3 -m unittest discover -s tests -p "
        "test_check_pointing_floor.py -v\n"
        "      - name: Beginning statement mutations fail to compile; finite check; note\n"
        "        env:\n"
        "          OMEGA_TEST_LEAN_MUTATIONS: \"1\"\n"
        "        run: |\n"
        "          python3 -m unittest discover -s tests -p "
        "test_beginning_mutations.py -v\n"
        "          python3 scripts/check_beginning.py\n"
        "          python3 -m unittest discover -s tests -p "
        "test_check_beginning.py -v\n"
        "          python3 -m unittest discover -s tests -p "
        "test_first_50_steps_note.py -v\n"
        "      - name: Check Omega admission replay against WDP histories\n"
    )
    text = replace_once(text, anchor, step, "workflow anchor")
    path.write_text(text, encoding="utf-8", newline="\n")
    print("workflow: module count", old_n, "->", old_n + 1, "and one step added")


# Count literals by key. Each rule: (count name, regex whose group 1 is the number, regex the
# previous line must match or None). A rule applies only where its context matches, and the
# number found there must equal the count before this slice or the count after it.
RULES = [
    ("nodes", r'\["total_nodes"\], (\d+)\)', None),
    ("nodes", r'\["total_nodes_audited"\], (\d+)\)', None),
    ("nodes", r"len\((?:order|seen|dag_ids|dag_node_ids|catalog_node_ids)\), (\d+)\)", None),
    ("nodes", r"calc_perfected \+ calc_cond \+ calc_non_perf, (\d+)\)", None),
    ("edges", r'\["total_edges"\], (\d+)\)', None),
    ("edges", r'len\(self\.dag\["edges"\]\), (\d+)\)', None),
    ("edges_plus_1", r"len\(dups\), (\d+)\)", None),
    ("admission", r'\["requires_admission_edges"\], (\d+)\)', None),
    ("admission", r"len\(adm_edges\), (\d+)\)", None),
    ("admission", r"All (\d+) admission edges exist", None),
    ("admission_minus_1", r"len\(dropped\), (\d+)\)", r"dropped = adm_edges\[:-1\]"),
    ("derived", r'(?:\["bucket_counts"\]|counts), \{"DERIVED": (\d+), "OWED"', None),
    ("derived_minus_1", r'bad_buckets = \{"DERIVED": (\d+), "OWED"', None),
    ("derived", r'bad_buckets\["DERIVED"\], (\d+)\)', None),
    ("derived", r"Bucket count mismatch for DERIVED: declared=999, actual=(\d+)", None),
    ("modules", r'\["lean_modules_verified"\], (\d+)\)', None),
    ("modules", r'\["lean_formalized_total_modules"\], (\d+)\)', None),
    ("modules", r'len\(self\.dag\["lean_inventory"\]\), (\d+)\)', None),
    ("theorems", r'\["total_lean_theorems"\], (\d+)\)', None),
    ("theorems", r'\["lean_formalized_total_theorems"\], (\d+)\)', None),
    ("theorems", r"assertEqual\(total_thms, (\d+)\)", None),
    ("theorems", r"assertEqual\(total, (\d+)\)", None),
    ("theorems", r"assertNotEqual\(total \+ 1, (\d+)\)", None),
    ("perfected", r'\["perfected_count"\], (\d+)\)', None),
    ("perfected", r"len\(perfected\), (\d+)\)", None),
    ("scripts", r'\["python_unique_check_scripts"\], (\d+)\)', None),
    ("wdp_files", r"len\(wdp_lean_files\), (\d+)\)", None),
    ("non_perfected", r'\["non_perfected_count"\], (\d+)\)', None),
]
# Lines with a count literal, per file, at main b163f83 (read from the files before the run).
EXPECTED_LINES = {
    "tests/test_derivation_dag.py": 6,
    "tests/test_adversarial_dag_stress.py": 4,
    "tests/test_dag_mutations.py": 8,
    "tests/test_e2e_wdp_suite.py": 27,
    "tests/test_test_gap_catalog.py": 4,
    "tests/test_tripartite_correspondence_audit.py": 8,
}
# Counts of the generated audit at main b163f83; they are not derivable from the DAG.
AUDIT_BASE = {"perfected": 393, "non_perfected": 74, "scripts": 207}


def update_literals():
    data = json.loads((ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))
    assert any(n["id"] == NID for n in data["nodes"]), "run the register phase first"
    b, a = before_counts(data), dag_counts(data)
    audit = json.loads((ROOT / "dag/tripartite_correspondence_audit.json").read_text("utf-8"))
    summary = audit["summary"]
    assert summary["total_nodes"] == a["nodes"], "regenerate the audit before this phase"
    old = {
        "nodes": b["nodes"], "edges": b["edges"], "edges_plus_1": b["edges"] + 1,
        "admission": b["admission"], "admission_minus_1": b["admission"] - 1,
        "derived": b["derived"], "derived_minus_1": b["derived"] - 1,
        "modules": b["modules"], "theorems": b["theorems"],
        "perfected": AUDIT_BASE["perfected"], "non_perfected": AUDIT_BASE["non_perfected"],
        "scripts": AUDIT_BASE["scripts"],
        "wdp_files": b["wdp_files"],
    }
    new = {
        "nodes": a["nodes"], "edges": a["edges"], "edges_plus_1": a["edges"] + 1,
        "admission": a["admission"], "admission_minus_1": a["admission"] - 1,
        "derived": a["derived"], "derived_minus_1": a["derived"] - 1,
        "modules": a["modules"], "theorems": a["theorems"],
        "perfected": summary["perfected_count"],
        "non_perfected": summary["non_perfected_count"],
        "scripts": summary["python_unique_check_scripts"],
        "wdp_files": a["wdp_files"],
    }
    assert new["perfected"] == old["perfected"] + 1 and new["non_perfected"] == old["non_perfected"], (
        "the node is not counted as perfected: record the gated receipt and regenerate first",
        summary["perfected_count"], summary["non_perfected_count"])
    for key in old:
        print(f"literals: {key}: {old[key]} -> {new[key]}")
    compiled = [(key, re.compile(rx), re.compile(ctx) if ctx else None) for key, rx, ctx in RULES]
    for rel, expected in EXPECTED_LINES.items():
        path = ROOT / rel
        raw = path.read_bytes()
        crlf = b"\r\n" in raw
        lines = raw.decode("utf-8").split("\n")
        changed = already = 0
        for i, line in enumerate(lines):
            for key, rx, ctx in compiled:
                m = rx.search(line)
                if not m or (ctx and not ctx.search(lines[i - 1])):
                    continue
                found = int(m.group(1))
                if found == new[key]:
                    already += 1
                    continue
                assert found == old[key], (rel, i + 1, key, "found", found, "expected", old[key])
                lines[i] = line[:m.start(1)] + str(new[key]) + line[m.end(1):]
                line = lines[i]
                changed += 1
        assert changed + already == expected, (rel, "lines matched", changed + already,
                                               "expected", expected)
        path.write_bytes("\n".join(lines).encode("utf-8"))
        print(f"literals: {rel}: {changed} replaced, {already} already current"
              + (" (CRLF file)" if crlf else ""))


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
    for text in (TITLE, STATEMENT, json.dumps(ADV1), json.dumps(ADV2)):
        assert "gtoc" not in text.lower()
    print("hygiene: clean")


if __name__ == "__main__":
    if PHASE == "register":
        hygiene()
        before, after = register_dag()
        register_critiques()
        register_workflow()
        if before is not None:
            register_readme(before, after)
    elif PHASE == "literals":
        update_literals()
    else:
        raise SystemExit("phase must be register or literals")
