"""Tests for scripts/check_gate_mutation_controls.py. OPERATIONAL check.

The decision is tested on Lean output and gate verdicts recorded from a Lean 4.33.0
run of the seven controls (the gate verdicts come from check() of
scripts/check_primitive_difference.py, run by run_gate). The Lean run itself is gated by OMEGA_TEST_GATE_MUTATIONS=1 (or the
repository's OMEGA_TEST_LEAN_MUTATIONS=1) and needs a built .lake.
"""
from __future__ import annotations

import copy
import importlib.util
import os
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_gate_mutation_controls.py"
spec = importlib.util.spec_from_file_location("check_gate_mutation_controls", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

G = 'OMEGA_GATE_CONTROL\t{"anchored":true,"collected_axioms":%s,"is_theorem":true,"pinned":%s,"vacuous_binders":%s}\n'

LEX = {"accepted": False, "error": "Unsupported declaration or proof placeholder in module"}
OK = {"accepted": True}

# Recorded 2026-11-11, Lean (version 4.33.0, x86_64-unknown-linux-gnu); every exit 0.
# Third entry: the verdict of the gate's own check() on the control (run_gate).
RECORDED = {
    "native_decide": (0, "'candidate' depends on axioms: [propext, Quot.sound, candidate._native.native_decide.ax_1_1]\n"
                      + G % ('["propext","Quot.sound","candidate._native.native_decide.ax_1_1"]', "true", "[]"), LEX),
    "classical_em": (0, "'candidate' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                     + G % ('["propext","Classical.choice","Quot.sound"]', "true", "[]"),
                     {"accepted": False, "error": "Unexpected theorem dependencies: candidate "
                                                  "['propext', 'Classical.choice', 'Quot.sound']"}),
    "fabricated_axiom": (0, "'candidate' depends on axioms: [fabricated, propext]\n"
                         + G % ('["fabricated","propext"]', "true", "[]"), LEX),
    "false_hypothesis": (0, "'candidate' depends on axioms: [propext]\n"
                         + G % ('["propext"]', "false", '["h"]'), OK),
    "statement_pin": (0, "'candidate' depends on axioms: [propext]\n" + G % ('["propext"]', "false", "[]"), OK),
    "comment_sorry_lexical_only": (0, "'candidate' depends on axioms: [propext, Quot.sound]\n"
                                   + G % ('["propext","Quot.sound"]', "true", "[]"), LEX),
    "valid_control": (0, "'candidate' depends on axioms: [propext, Quot.sound]\n"
                      + G % ('["propext","Quot.sound"]', "true", "[]"), OK),
}
PATTERN = m.gate_lexical_pattern()
ALLOWED = m.gate_allowed()


def decide_codes(runs=None, pattern=PATTERN):
    return m.codes(m.decide(RECORDED if runs is None else runs, pattern, ALLOWED))


def with_run(cid, rc=None, out=None, replace=None, gate=None):
    runs = copy.deepcopy(RECORDED)
    old_rc, old_out, old_gate = runs[cid]
    new_out = old_out if out is None else out
    if replace:
        new_out = new_out.replace(*replace)
    runs[cid] = (old_rc if rc is None else rc, new_out, old_gate if gate is None else gate)
    return runs


def _build_missing_codes():
    with tempfile.TemporaryDirectory() as tmp:
        return m.codes({"refusals": m.build_missing(Path(tmp))})


INJECTIONS = [
    {"code": "CONTROL_ACCEPTED", "name": "classical_em_gate_axiom_test_deleted",
     "run": lambda: decide_codes(with_run("classical_em", gate=OK))},
    {"code": "CONTROL_WRONG_REASON", "name": "vacuity_layer_blind",
     "run": lambda: decide_codes(with_run("false_hypothesis", replace=('["h"]', "[]")))},
    {"code": "VALID_CONTROL_REFUSED", "name": "valid_pin_fails",
     "run": lambda: decide_codes(with_run("valid_control", replace=('"pinned":true', '"pinned":false')))},
    {"code": "CONTROL_DID_NOT_COMPILE", "name": "valid_exit_1",
     "run": lambda: decide_codes(with_run("valid_control", rc=1))},
    {"code": "TARGET_UNANCHORED", "name": "anchor_false",
     "run": lambda: decide_codes(with_run("statement_pin", replace=('"anchored":true', '"anchored":false')))},
    {"code": "MALFORMED_OUTPUT", "name": "gate_verdict_missing",
     "run": lambda: decide_codes(with_run("valid_control", gate={"accepted": "yes"}))},
    {"code": "MALFORMED_OUTPUT", "name": "guard_line_missing",
     "run": lambda: decide_codes(with_run("valid_control", out="'candidate' depends on axioms: [propext]\n"))},
    {"code": "GATE_PATTERN_NOT_FOUND", "name": "pattern_absent",
     "run": lambda: decide_codes(pattern=None)},
    {"code": "BUILD_MISSING", "name": "empty_lake_dir", "run": _build_missing_codes},
]


class GateReading(unittest.TestCase):
    def test_pattern_read_from_gate_source(self):
        self.assertIsNotNone(PATTERN)
        for token in ("axiom", "sorry", "native_decide"):
            self.assertIn(token, PATTERN)

    def test_allowed_set_is_gate_policy(self):
        self.assertEqual(ALLOWED, frozenset({"propext", "Quot.sound"}))

    def test_printed_axioms_format(self):
        self.assertEqual(m.printed_axioms("'candidate' does not depend on any axioms\n"), [])
        self.assertIsNone(m.printed_axioms("'other' depends on axioms: [propext]\n"))


class Decision(unittest.TestCase):
    def test_recorded_runs_pass_with_named_reasons(self):
        report = m.decide(RECORDED, PATTERN, ALLOWED)
        self.assertEqual(report["refusals"], [])
        observed = {r["control"]: r["observed"] for r in report["controls"]}
        self.assertEqual(observed, {
            "native_decide": "gate_lexical:native_decide",
            "classical_em": "gate_axioms:Classical.choice",
            "fabricated_axiom": "gate_lexical:axiom",
            "false_hypothesis": "script_vacuity:h",
            "statement_pin": "script_pin",
            "comment_sorry_lexical_only": "gate_lexical:sorry",
            "valid_control": None,
        })

    def test_summary_splits_gate_and_script_refusals(self):
        summary = m.summary(m.decide(RECORDED, PATTERN, ALLOWED))
        self.assertEqual(summary["kernel_controls_refused"], 5)
        self.assertEqual(summary["refused_by_gate"], ["classical_em", "fabricated_axiom", "native_decide"])
        self.assertEqual(summary["refused_by_script_only"], ["false_hypothesis", "statement_pin"])
        self.assertEqual(summary["gate_accepts"], ["false_hypothesis", "statement_pin"])

    def test_gate_refusal_is_the_gate_verdict_not_the_printed_axioms(self):
        # The printed axioms still list Classical.choice; only the gate verdict decides.
        report = m.decide(with_run("classical_em", gate=OK), PATTERN, ALLOWED)
        row = {r["control"]: r for r in report["controls"]}["classical_em"]
        self.assertIsNone(row["layers"]["gate"])
        self.assertEqual(row["printed_outside_gate_set"], ["Classical.choice"])
        self.assertEqual(m.codes(report), ["CONTROL_ACCEPTED"])

    def test_printed_axioms_outside_gate_set_are_informational(self):
        report = m.decide(RECORDED, PATTERN, ALLOWED)
        rows = {r["control"]: r for r in report["controls"]}
        self.assertEqual(rows["native_decide"]["printed_outside_gate_set"],
                         ["candidate._native.native_decide.ax_1_1"])
        self.assertEqual(rows["fabricated_axiom"]["printed_outside_gate_set"], ["fabricated"])

    def test_injections_exact(self):
        for inj in INJECTIONS:
            with self.subTest(inj["name"]):
                self.assertEqual(list(inj["run"]()), [inj["code"]])


@unittest.skipUnless(os.environ.get("OMEGA_TEST_GATE_MUTATIONS") == "1"
                     or os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_GATE_MUTATIONS=1 to compile the Lean controls (needs lake build)")
class LeanControls(unittest.TestCase):
    def test_live_controls(self):
        self.assertEqual(m.build_missing(), [])
        report = m.decide(m.run_controls(), PATTERN, ALLOWED)
        self.assertEqual(report["refusals"], [], report)
        self.assertEqual(m.summary(report)["refused_by_script_only"],
                         ["false_hypothesis", "statement_pin"])

    def test_gate_with_axiom_test_deleted_lets_classical_em_through(self):
        source = m.GATE.read_text(encoding="utf-8")
        line = "        if set(axioms) - allowed_axioms:\n"
        self.assertEqual(source.count(line), 1)
        (ROOT / ".lake").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
            mutant = Path(tmp) / "check_primitive_difference.py"
            mutant.write_text(source.replace(line, "        if False:\n"), encoding="utf-8")
            controls = {k: m.CONTROLS[k] for k in ("classical_em", "valid_control")}
            report = m.decide(m.run_controls(controls, gate_path=mutant), PATTERN, ALLOWED, controls)
        self.assertEqual([(r["code"], r["control"]) for r in report["refusals"]],
                         [("CONTROL_ACCEPTED", "classical_em")])


if __name__ == "__main__":
    unittest.main()
