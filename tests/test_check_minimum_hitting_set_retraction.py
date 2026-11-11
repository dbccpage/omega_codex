"""Tests for scripts/check_minimum_hitting_set_retraction.py (all minimum retractions by
brute force and by branching, census at 5 hypotheses, weight stage, three property checks).
FINITE_COMPUTATION on the declared bound.
"""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_minimum_hitting_set_retraction.py"

spec = importlib.util.spec_from_file_location("check_minimum_hitting_set_retraction", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RESULT = m.run_checks()


class T(unittest.TestCase):
    def test_control(self):
        self.assertTrue(RESULT["control_ok"])

    def test_negative_cases_each_refused(self):
        self.assertEqual(len(RESULT["negative_cases"]), 4)
        for name, refused in RESULT["negative_cases"].items():
            self.assertTrue(refused, name)

    def test_non_hitting_refused_directly(self):
        self.assertTrue(m.verify_retraction((0,), (), [(0, 1), (2, 3)]))

    def test_non_minimum_named_instance(self):
        conf = [(0, 1), (2, 3)]
        self.assertFalse(m.verify_retraction((0, 1, 2, 3), (), conf))
        self.assertTrue(m.verify_minimum((0, 1, 2, 3), (), conf))
        self.assertFalse(m.verify_minimum((0, 2), (), conf))

    def test_axiom_retraction_refused(self):
        self.assertTrue(m.verify_retraction((1,), (1,), [(0, 1)]))
        self.assertEqual(m.property_checks((1,), [(0, 1)], (1,)), ["axiom_retracted"])
        self.assertEqual(m.property_checks((), [(0, 1)], (1,)), [])

    def test_weight_stage(self):
        self.assertEqual(m.weight_stage([(0, 3), (1, 2), (2, 3)]), [(0, 3), (1, 2)])
        self.assertEqual(m.weight_stage([]), [])

    def test_all_axiom_conflict_refused(self):
        self.assertIsNone(m.method_a((1, 2), [(1, 2)])[0])
        self.assertIsNone(m.method_b((1, 2), [(1, 2)]))

    def test_counts_match_expected(self):
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])
        for k, v in m.EXPECTED.items():
            self.assertEqual(RESULT[k], v, k)

    def test_no_disagreement_and_no_property_failure(self):
        self.assertEqual(RESULT["method_disagreements"], 0)
        self.assertTrue(all(v == 0 for v in RESULT["property_failures"].values()))

    def test_tie_break_order(self):
        a, _ = m.method_a((), [(0, 1), (0, 2), (1, 2)])
        self.assertEqual(a[0], (0, 1))

    def test_main_end_to_end(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        out = buf.getvalue()
        self.assertEqual(code, 0)
        self.assertIn("PASS", out)
        self.assertIn("FINITE_COMPUTATION", out)

    def test_mutation_scalar_counts(self):
        for key in ("non_unique_minimum", "non_unique_after_weight", "property_checks",
                    "refused_all_axiom_conflict"):
            mut = copy.deepcopy(m.EXPECTED)
            mut[key] += 1
            r = m.run_checks(expected=mut)
            self.assertFalse(r["ok"])
            self.assertIn(key, [x["count"] for x in r["mismatches"]])

    def test_mutation_distribution(self):
        mut = copy.deepcopy(m.EXPECTED)
        mut["min_size_distribution"]["2"] += 1
        r = m.run_checks(expected=mut)
        self.assertFalse(r["ok"])
        self.assertIn("min_size_distribution", [x["count"] for x in r["mismatches"]])


if __name__ == "__main__":
    unittest.main()
