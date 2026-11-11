#!/usr/bin/env python3
"""Append-only registration of the exchange sign character node. Re-runnable: each step
checks first. Adapted from three_action_principles/holonomy_bridge_slice/bridge_register.py.

Usage: python3 sign_register.py <repo root> <stage> [node id]
  stage 1: lakefile root and the checker tables (then build and write the receipt)
  stage 2: DAG node, critique block, workflow step, count literals in the six test files
           (then run the two generators and restore CRLF on the three audit files)
The node id defaults to DER-330 (outside the blocks DER-196..329 held by two other threads).
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve()
STAGE = sys.argv[2]
NID = sys.argv[3] if len(sys.argv) > 3 else "DER-330"
MODULE = "WitnessedDifference.ExchangeSignCharacter"
LEAN = "lean4/WitnessedDifference/ExchangeSignCharacter.lean"
RECEIPT = "docs/wdp_exchange_sign_character_verification.json"
DOC = "docs/wdp_exchange_sign_character.md"
CODE = "ASS-EXCHANGE-CHARACTER-SIGN-NOT-FORCED"
LAYER = "1_PRE_SEAL_MARK_AND_TORSOR"
TITLE = ("Characters of the Two-Point Exchange: Exactly Trivial and Sign; the Sign Follows Only "
         "from Supplied Nontriviality, and Relative Labels Need a Basepoint")
PY_CHECKS = [
    "scripts/check_primitive_difference.py",
    "tests/test_exchange_sign_character_mutations.py",
]
TEST_FILES = [
    "tests/test_derivation_dag.py", "tests/test_adversarial_dag_stress.py",
    "tests/test_dag_mutations.py", "tests/test_e2e_wdp_suite.py",
    "tests/test_test_gap_catalog.py", "tests/test_tripartite_correspondence_audit.py",
]

STATEMENT = (
    "In lean4/WitnessedDifference/ExchangeSignCharacter.lean (a core-only reconstruction of "
    "part of 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, file "
    "research/admission_sign_shadow/lean/AdmissionSignShadow/Core.lean, claim ledger entries "
    "ASS-01 to ASS-03; restated on the C2 torsor of DER-02 instead of the source's own carrier; "
    "formal distinctions over declared two-element carriers, none an operational specification "
    "or a performed witnessing, and none a statement about a physical system, a fermion or an "
    "experiment). An exchange character is a map from the DER-02 group (C2, c2Mul) to the "
    "polarities {positive, negative} that sends e to positive and products to products. There "
    "are exactly two, the trivial character and the sign (character_classification, "
    "trivial_and_sign_are_characters), and the character laws allow the trivial one "
    "(character_laws_do_not_force_nontrivial). If operational nontriviality (the exchange r is "
    "not sent to positive) is supplied, r is sent to negative, the character is the sign, and "
    "the integer calibration gives -1 (nontrivial_exchange_is_negative, "
    "nontrivial_character_unique, nontrivial_exchange_toInt, with toInt_mul). Operational "
    "nontriviality is equivalent to faithfulness of the character, through DER-02 "
    "c2_faithful_injective (operational_nontrivial_iff_faithful), and, for every basepoint, to "
    "the value of the counterpart relative to the basepoint differing from the value of the "
    "basepoint, where relative values are the character of c2Displacement "
    "(operational_nontrivial_iff_labels_separate). A relative label on Bool (the counterpart "
    "negates the label) is one of exactly two, it is unique once the value at false is chosen, "
    "and global negation preserves the property (relative_label_classification, "
    "relative_label_unique_after_basepoint, global_neg_preserves_relative); the sign read from "
    "either basepoint is such a label, and the two readings differ by global negation "
    "(sign_exchange_relative, sign_relative_is_label, sign_global_basepoint_flip). Not "
    "restated because already in the repository: the free transitive action and the unique "
    "displacement (DER-02), the additive classification of characters of Z/N (DER-174 "
    "character_is_index), the refusal of a fixed-point-free involution on three points "
    "(LocalGlobalObstruction). Admissions: S0_lean_core_host and the DER-02 carrier; "
    "operational nontriviality and a basepoint value enter only as hypotheses; toInt is a "
    "chosen calibration. OPEN/OWED, not carried: a source inside the Codex for operational "
    "nontriviality (ASS-11 of the source keeps the end-to-end connector open); the occurrence "
    "count, the count calibration, the pair correspondence and the mixing readouts of the same "
    "source file; any statement about a double cover with loops."
)

EDGES = [
    ("OWE-01", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("DER-02", "derives",
     "imports TorsorAndOperations and uses C2, c2Mul, c2Displacement and c2_faithful_injective: "
     "characters are maps on the DER-02 group and relative values are characters of the "
     "displacement"),
    ("DER-01", "derives",
     "uses counterpart and difference of PrimitiveDifference in the relative values and the "
     "relative labels"),
]

ADV1 = {
    "soundness": (
        "Verified across 15 Lean theorems in WitnessedDifference.ExchangeSignCharacter; every "
        "one reports no axioms. The classification statements quantify over every character and "
        "every label on the declared carriers. Checked before registration: 15 statement "
        "mutants fail to compile, among them the removal of each nontriviality and basepoint "
        "hypothesis. A reconstruction of legacy statements that had Lean proofs at the source "
        "revision; no independent review of this file has been run."),
    "prose_vs_code": (
        "Node statement follows the module docstring. Against the source file: the carrier, "
        "the exchange, the action and the three-point statement of the source are not restated, "
        "since DER-02 and LocalGlobalObstruction carry them; one statement is added "
        "(operational_nontrivial_iff_faithful); docs/wdp_exchange_sign_character.md lists the "
        "correspondence."),
    "boundaries_assumptions": (
        "Admissions and chosen conditions: S0_lean_core_host, the DER-02 carrier, operational "
        "nontriviality and a basepoint value as hypotheses, the calibration toInt. Not carried "
        "or left open: a Codex source for nontriviality; the count and mixing statements of the "
        "source file; a double cover with loops."),
    "missing_unit": (
        "Unit: (1) The multiplicative classification against DER-174 at N = 2 as one Lean "
        "statement; (2) characters of C2 with values in a group with more than two elements."),
    "missing_integration": (
        "Integration: Seam test connecting DER-02 and DER-174 to " + NID + " on the sign "
        "character read from both basepoints."),
    "missing_e2e": (
        "End-to-End: Receipt regeneration plus DAG validation run covering "
        "docs/wdp_exchange_sign_character_verification.json."),
    "missing_mutation": (
        "Mutation: Extend the 15 statement mutants in "
        "tests/test_exchange_sign_character_mutations.py with mutants of the relative value "
        "definition."),
}

ADV2 = {
    "id": NID,
    "code": CODE,
    "layer": LAYER,
    "bucket": "DERIVED",
    "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
    "title": TITLE,
    "current_coverage": {
        "lean_theorems_count": 15,
        "python_checks": PY_CHECKS,
        "standalone_python_mechanization": False,
        "meta_validation_only": False,
        "incoming_edge_count": len(EDGES),
        "outgoing_edge_count": 0,
    },
    "missing_unit_tests": [
        "Unit tests of the two characters against the C2 multiplication table.",
        "Boundary unit tests of relative labels at both basepoints.",
    ],
    "missing_integration_tests": [
        "Upstream integration tests from DER-02 and DER-01.",
        "Receipt integration tests on docs/wdp_exchange_sign_character_verification.json.",
        "Admission integration tests for S0_lean_core_host.",
    ],
    "missing_end_to_end_tests": [
        "End-to-end receipt regeneration and verification.",
        "Full mutation suite execution via tests/test_exchange_sign_character_mutations.py.",
    ],
    "missing_mutation_tests": [
        "Hypothesis removal tests on the conditional sign statements.",
        "Lean theorem removal tests on WitnessedDifference.ExchangeSignCharacter.",
    ],
}


def register_lakefile():
    path = ROOT / "lakefile.toml"
    text = path.read_text(encoding="utf-8")
    if '"' + MODULE + '"' in text:
        print("lakefile: root already present")
        return
    old = '  "WitnessedDifference.RelativeHolonomyBridge"\n]'
    assert text.count(old) == 1, "unexpected lakefile tail"
    new = ('  "WitnessedDifference.RelativeHolonomyBridge",\n'
           "  # 19L57G1 admission_sign_shadow ASS-01..03 on the DER-02 torsor; core only.\n"
           '  "' + MODULE + '"\n]')
    path.write_text(text.replace(old, new), encoding="utf-8", newline="\n")
    print("lakefile: root added")


def register_checker():
    path = ROOT / "scripts/check_primitive_difference.py"
    text = path.read_text(encoding="utf-8")
    if '"' + MODULE + '"' in text:
        print("checker: tables already carry the module")
        return
    old_m = ('        "imports": ("WitnessedDifference.RelativePhaseWitness",),\n'
             "    },\n}\n")
    assert text.count(old_m) == 1, "unexpected MODULES tail"
    new_m = old_m[:-2] + (
        '    "' + MODULE + '": {\n'
        '        "namespace": "' + MODULE + '.",\n'
        '        "allowed_axioms": {"propext", "Quot.sound"},\n'
        '        "imports": ("TorsorAndOperations",),\n'
        "    },\n}\n")
    text = text.replace(old_m, new_m)
    old_r = ('    "WitnessedDifference.RelativeHolonomyBridge": '
             '"docs/wdp_relative_holonomy_bridge_verification.json",\n}\n')
    assert text.count(old_r) == 1, "unexpected RECEIPTS tail"
    new_r = old_r[:-2] + '    "' + MODULE + '": "' + RECEIPT + '",\n}\n'
    text = text.replace(old_r, new_r)
    path.write_text(text, encoding="utf-8", newline="\n")
    print("checker: MODULES and RECEIPTS extended")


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
        "research_map_refs": ["N04", "N08"],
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
    if "_EXCHANGE_SIGN_CHARACTER_ADV1" in text:
        print("critiques: block already present, nothing appended")
        return
    block = (
        "\n\n# 19L57G1 admission_sign_shadow ASS-01..03 (2026-11-11): one node, reconstruction.\n"
        "_EXCHANGE_SIGN_CHARACTER_ADV1 = " + py_literal({NID: ADV1}) + "\n\n"
        "_EXCHANGE_SIGN_CHARACTER_ADV2 = " + py_literal({NID: ADV2}) + "\n"
        "ADV1_WDP_CRITIQUES.update(_EXCHANGE_SIGN_CHARACTER_ADV1)\n"
        "ADV2_WDP_NODES.update(_EXCHANGE_SIGN_CHARACTER_ADV2)\n"
    )
    assert text.endswith("\n")
    path.write_text(text + block, encoding="utf-8", newline="\n")
    print("critiques: appended block for", NID)


def register_workflow(modules_before):
    path = ROOT / ".github/workflows/verify-genesis.yml"
    text = path.read_text(encoding="utf-8")
    if "test_exchange_sign_character_mutations.py" in text:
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
              "test_check_relative_holonomy_bridge.py -v\n"
              "      - name: Check Omega admission replay against WDP histories\n")
    assert text.count(anchor) == 1, "workflow anchor not found"
    step = (
        "          python3 -m unittest discover -s tests -p "
        "test_check_relative_holonomy_bridge.py -v\n"
        "      - name: Exchange sign character statement mutations fail to compile\n"
        "        env:\n"
        "          OMEGA_TEST_LEAN_MUTATIONS: \"1\"\n"
        "        run: |\n"
        "          python3 -m unittest discover -s tests -p "
        "test_exchange_sign_character_mutations.py -v\n"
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
    if STAGE == "1":
        register_lakefile()
        register_checker()
    elif STAGE == "2":
        hygiene()
        before, after = register_dag()
        register_critiques()
        if before is not None:
            register_workflow(before["modules"])
            bump_literals(before, after)
    else:
        raise SystemExit("stage must be 1 or 2")
