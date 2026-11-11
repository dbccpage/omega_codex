"""Tests for scripts/check_environment_axiom_census.py. OPERATIONAL check.

The decision and parsing are tested on output recorded from a Lean 4.33.0 run of the
generated census over three modules. The full census over every lakefile root runs
only with OMEGA_TEST_AXIOM_CENSUS=1 (it needs a built .lake).
"""
from __future__ import annotations

import importlib.util
import json
import os
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_environment_axiom_census.py"
spec = importlib.util.spec_from_file_location("check_environment_axiom_census", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

MODULES = ["PrimitiveDifference", "ZeroEquivalence", "WitnessedDifference.AxiomReport"]
POLICIES = {"PrimitiveDifference": frozenset({"propext"}),
            "ZeroEquivalence": frozenset({"propext", "Quot.sound"})}
DECLARES = {"PrimitiveDifference": True, "ZeroEquivalence": True,
            "WitnessedDifference.AxiomReport": False}

# Recorded 2026-11-11, Lean (version 4.33.0, x86_64-unknown-linux-gnu), exit 0;
# first_constants lists trimmed to one entry.
ROWS = [
    {"axioms": [{"axiom": "propext", "first_constants": [
        "OmegaCodex.PrimitiveDifference.reject_iff_identifies"]}],
     "constants": 55, "declared_axioms": [], "module": "PrimitiveDifference", "present": True,
     "theorems": 32},
    {"axioms": [{"axiom": "Quot.sound", "first_constants": [
        "OmegaCodex.ZeroEquivalence.rich_not_exact_descends"]},
                {"axiom": "propext", "first_constants": [
                    "OmegaCodex.ZeroEquivalence.rich_not_exact_descends"]}],
     "constants": 183, "declared_axioms": [], "module": "ZeroEquivalence", "present": True,
     "theorems": 114},
    {"axioms": [], "constants": 0, "declared_axioms": [], "module": "WitnessedDifference.AxiomReport",
     "present": True, "theorems": 0},
]


def render(rows, done=3):
    lines = ["info: unrelated line"] + [m.MARKER + json.dumps(r) for r in rows]
    if done is not None:
        lines.append(m.MARKER + json.dumps({"done": done}))
    return "\n".join(lines) + "\n"


def run(rows=None, rc=0, expected=None, requested=None, done=3, declares=DECLARES, text=None):
    rows = ROWS if rows is None else rows
    expected = MODULES if expected is None else expected
    requested = MODULES if requested is None else requested
    out = render(rows, done) if text is None else text
    return m.codes(m.decide(expected, requested, rc, out, POLICIES, declares))


def _edit(index, **changes):
    rows = json.loads(json.dumps(ROWS))
    rows[index].update(changes)
    return rows


def _build_missing_codes():
    with tempfile.TemporaryDirectory() as tmp:
        return m.codes({"refusals": m.build_refusals(MODULES, Path(tmp))})


INJECTIONS = [
    {"code": "CENSUS_EXIT_NONZERO", "name": "lean_exit_1", "run": lambda: run(rc=1)},
    {"code": "MODULE_LIST_EMPTY", "name": "no_modules",
     "run": lambda: run(rows=[], requested=[], expected=[], done=0)},
    {"code": "MODULE_LIST_SHORT", "name": "one_module_dropped_from_request",
     "run": lambda: run(rows=ROWS[:2], requested=MODULES[:2], done=2)},
    {"code": "MODULE_NOT_REPORTED", "name": "row_missing",
     "run": lambda: run(text=render(ROWS[:2], 3))},
    {"code": "MODULE_HAS_NO_CONSTANTS", "name": "declaring_module_empty",
     "run": lambda: run(rows=_edit(0, constants=0, axioms=[]))},
    {"code": "DECLARED_AXIOM", "name": "axiom_declared",
     "run": lambda: run(rows=_edit(1, declared_axioms=["OmegaCodex.ZeroEquivalence.fab"],
                                   axioms=ROWS[1]["axioms"] + [{"axiom": "OmegaCodex.ZeroEquivalence.fab",
                                                                "first_constants": []}]))},
    {"code": "DISALLOWED_DEPENDENCY", "name": "sorryAx_dependency",
     "run": lambda: run(rows=_edit(1, axioms=ROWS[1]["axioms"] + [
         {"axiom": "sorryAx", "first_constants": ["x"]}]))},
    {"code": "MALFORMED_OUTPUT", "name": "done_marker_missing", "run": lambda: run(done=None)},
    {"code": "BUILD_MISSING", "name": "empty_lake_dir", "run": _build_missing_codes},
]


class Decision(unittest.TestCase):
    def test_recorded_run_passes(self):
        report = m.decide(MODULES, MODULES, 0, render(ROWS), POLICIES, DECLARES)
        self.assertEqual(report["refusals"], [])
        self.assertEqual(report["empty_by_source"], ["WitnessedDifference.AxiomReport"])
        self.assertEqual([r["policy"] for r in report["modules"]],
                         ["check_primitive_difference.MODULES"] * 2 + ["ceiling"])

    def test_module_policy_is_per_module(self):
        # Quot.sound is in the ceiling but outside PrimitiveDifference's own set.
        rows = _edit(0, axioms=ROWS[0]["axioms"] + [{"axiom": "Quot.sound", "first_constants": []}])
        self.assertEqual(run(rows=rows), ["DISALLOWED_DEPENDENCY"])

    def test_classical_choice_never_allowed(self):
        self.assertNotIn("Classical.choice", m.allowed_for("X", {"X": {"Classical.choice"}})[0])
        rows = _edit(1, axioms=[{"axiom": "Classical.choice", "first_constants": []}])
        self.assertEqual(run(rows=rows), ["DISALLOWED_DEPENDENCY"])

    def test_zero_constants_refused_without_source_info(self):
        self.assertEqual(run(declares=None), ["MODULE_HAS_NO_CONSTANTS"])

    def test_malformed_axiom_rows_refused_not_raised(self):
        for axioms in ([{"x": 1}], [{"axiom": 3, "first_constants": []}], ["propext"]):
            with self.subTest(axioms=axioms):
                self.assertEqual(run(rows=_edit(0, axioms=axioms)), ["MALFORMED_OUTPUT"])
        self.assertEqual(run(rows=_edit(0, declared_axioms=[None])), ["MALFORMED_OUTPUT"])
        self.assertEqual(run(text=m.MARKER + "not json\n"), ["MALFORMED_OUTPUT"])

    def test_build_refusal_is_the_one_main_reports(self):
        with tempfile.TemporaryDirectory() as tmp:
            rows = m.build_refusals(MODULES, Path(tmp))
        self.assertEqual([r["code"] for r in rows], ["BUILD_MISSING"])
        self.assertEqual(rows[0]["count"], len(MODULES))

    def test_injections_exact(self):
        for inj in INJECTIONS:
            with self.subTest(inj["name"]):
                self.assertEqual(list(inj["run"]()), [inj["code"]])


class ModuleList(unittest.TestCase):
    def test_lakefile_list_and_fallback_agree(self):
        modules = m.lakefile_modules()
        self.assertGreater(len(modules), 200)
        self.assertEqual(len(modules), len(set(modules)))
        text = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
        fallback = []
        for lib in m._lean_libs_fallback(text):
            for r in lib.get("roots") or [lib["name"]]:
                if r not in fallback:
                    fallback.append(r)
        self.assertEqual(modules, fallback)

    def test_rendered_program_names_every_module(self):
        src = m.render_lean(MODULES)
        for mod in MODULES:
            self.assertIn("import " + mod + "\n", src)
            self.assertIn("`" + mod, src)

    def test_report_only_sources_detected(self):
        self.assertFalse(m.source_declares("WitnessedDifference.AxiomReport"))
        self.assertTrue(m.source_declares("PrimitiveDifference"))


@unittest.skipUnless(os.environ.get("OMEGA_TEST_AXIOM_CENSUS") == "1",
                     "set OMEGA_TEST_AXIOM_CENSUS=1 to run the Lean census (needs lake build)")
class FullCensus(unittest.TestCase):
    def test_full_census_passes(self):
        modules = m.lakefile_modules()
        self.assertEqual(m.build_missing(modules), [])
        rc, out, err, _ = m.run_census(modules)
        declares = {mod: m.source_declares(mod) for mod in modules}
        report = m.decide(modules, modules, rc, out, m.gate_policies(), declares)
        self.assertEqual(report["refusals"], [], (out + err)[-2000:])
        self.assertEqual(len(report["modules"]), len(modules))

    def test_short_live_list_refused(self):
        modules = m.lakefile_modules()
        rc, out, _, _ = m.run_census(modules[:3])
        report = m.decide(modules, modules[:3], rc, out, m.gate_policies())
        self.assertIn("MODULE_LIST_SHORT", m.codes(report))


if __name__ == "__main__":
    unittest.main()
