"""Tests for scripts/check_morphism_classes.py. FINITE_COMPUTATION at carrier size at most 3."""
from __future__ import annotations

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_morphism_classes.py"
spec = importlib.util.spec_from_file_location("check_morphism_classes", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


class MorphismClassesCheckTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.res = m.run_checks()

    def test_run_passes(self):
        self.assertTrue(self.res["ok"], self.res["mismatches"])
        self.assertEqual(self.res["label"], "FINITE_COMPUTATION")
        self.assertEqual(self.res["max_carrier"], 3)

    def test_counts(self):
        r = self.res
        self.assertEqual((r["candidates"], r["classes"], r["primary_cells"]), (32, 32, 1024))
        self.assertEqual((r["primary_objects"], r["secondary_objects"]), (2337, 196))
        self.assertEqual((r["primary_initial_cells"], r["secondary_initial_cells"]), (20, 16))

    def test_admitting_classes(self):
        self.assertEqual(sorted(self.res["primary_admitting"]), ["{P,E}", "{P,NE}", "{P}"])
        self.assertEqual(sorted(self.res["secondary_admitting"]),
                         ["{P,E,I}", "{P,E}", "{P,I}", "{P,NE,I}", "{P,NE}", "{P}"])

    def test_main_prints_pass(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertTrue(buf.getvalue().rstrip().endswith("PASS"))

    def _broken(self, cond, value):
        real = m.holds
        return lambda c, cand, obj, f: value(cand, obj, f) if c == cond else real(c, cand, obj, f)

    def test_point_condition_that_always_holds_is_refused(self):
        with mock.patch.object(m, "holds", self._broken("P", lambda *_: True)):
            self.assertFalse(m.run_checks()["ok"])

    def test_non_edge_condition_read_as_edge_condition_is_refused(self):
        real = m.holds
        swapped = lambda c, cand, obj, f: real("E" if c == "NE" else c, cand, obj, f)
        with mock.patch.object(m, "holds", swapped):
            self.assertFalse(m.run_checks()["ok"])

    def test_injectivity_that_always_holds_is_refused(self):
        # then {P,I} is initial over the primary class as well
        with mock.patch.object(m, "holds", self._broken("I", lambda *_: True)):
            self.assertFalse(m.run_checks()["ok"])

    def test_surjectivity_that_always_holds_is_refused(self):
        with mock.patch.object(m, "holds", self._broken("S", lambda *_: True)):
            self.assertFalse(m.run_checks()["ok"])

    def test_bound_two_is_refused(self):
        # without three-point objects the counts change and S is not excluded
        with mock.patch.object(m, "MAX_CARRIER", 2):
            self.assertFalse(m.run_checks()["ok"])

    def test_objects_without_the_asserted_pair_are_refused(self):
        everything = lambda n, irr: [(n, r, a, b) for r in m.relations(n)
                                     for a in range(n) for b in range(n)
                                     if not (irr and m.has_loop(r))]
        with mock.patch.object(m, "objects", everything):
            self.assertFalse(m.run_checks()["ok"])

    def test_loop_detector_that_sees_nothing_is_refused(self):
        with mock.patch.object(m, "has_loop", lambda rel: False):
            self.assertFalse(m.run_checks()["ok"])


if __name__ == "__main__":
    unittest.main()
