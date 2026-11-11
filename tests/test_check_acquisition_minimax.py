"""Tests for scripts/check_acquisition_minimax.py. FINITE_COMPUTATION, CW@15df75f."""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_acquisition_minimax.py"
spec = importlib.util.spec_from_file_location("check_acquisition_minimax", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

COMPUTED = m.compute()
RESULT = m.run_checks(computed=COMPUTED)


class AcquisitionMinimaxTests(unittest.TestCase):
    def test_pass(self) -> None:
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])

    def test_fixture_values(self) -> None:
        f = m.institution()
        self.assertEqual(m.solve(f, "action")[0], 1)
        self.assertEqual(m.solve(f, "identity")[0], 11)
        self.assertEqual(m.fixed_cost(f, "action"), 1)
        self.assertEqual(m.fixed_cost(f, "identity"), 11)
        self.assertEqual(m.brute_force(f, "identity")[0], 11)
        self.assertEqual(m.conflicts(f), [("m1", "m2", "m3")])
        g = m.four_models()
        self.assertEqual((m.solve(g)[0], m.fixed_cost(g)), (2, 3))

    def test_no_solution_is_explicit(self) -> None:
        f = m.institution()
        f["tests"] = {"constant": {"cost": 1, "outcomes": {"m1": "0", "m2": "0", "m3": "0"}}}
        self.assertEqual(m.solve(f), (m.NO_SOLUTION, None))
        self.assertEqual(m.fixed_cost(f), m.NO_SOLUTION)
        self.assertEqual(m.impossible_class(f, "action"), ("m1", "m2", "m3"))
        self.assertTrue(m.check_certificate(f, ["m1", "m2", "m3"], "action"))

    def test_counts(self) -> None:
        r = RESULT["results"]
        self.assertEqual(r["policy_census"], {"cases": 585, "disagreements": 0})
        self.assertEqual(r["two_model"], {"cases": 144, "disagreements": 0})
        self.assertEqual(r["census"]["brute_disagreements"], 0)
        self.assertEqual(r["census_four"]["certificate_disagreements"], 0)
        self.assertGreater(r["census_four"]["adaptive_strictly_cheaper"], 0)

    def test_refusal_codes(self) -> None:
        for row in RESULT["results"]["refusals"]:
            self.assertEqual(row["raised"], row["expected"], row["name"])
        f = m.institution()
        f["tests"]["t2"]["cost"] = 0
        with self.assertRaises(m.Refusal) as c:
            m.solve(f)
        self.assertEqual(c.exception.code, "R_COST_NOT_POSITIVE")

    def test_uninformative_test_in_tree_refused(self) -> None:
        names = [row["name"] for row in RESULT["results"]["refusals"]]
        self.assertIn("tree_uninformative_test", names)
        f = m.institution()
        f["tests"]["constant"] = {"cost": 1, "outcomes": {"m1": "0", "m2": "0", "m3": "0"}}
        vi, ti = m.solve(m.institution(), "identity")
        with self.assertRaises(m.Refusal) as c:
            m.replay(f, {"test": "constant", "children": {"0": ti}}, vi + 1, "identity")
        self.assertEqual(c.exception.code, "R_TREE_BRANCHES")

    def test_refusal_in_compute_is_fail_json(self) -> None:
        saved = m.compute

        def broken():
            raise m.Refusal("R_TREE_COST", "injected")

        try:
            m.compute = broken
            r = m.run_checks()
        finally:
            m.compute = saved
        self.assertFalse(r["ok"])
        self.assertEqual(r["mismatches"][0], {"count": "compute", "got": "R_TREE_COST",
                                              "expected": None})

    def test_mutated_expectation_fails(self) -> None:
        for key, sub in (("institution", "identity"), ("four_models", "fixed"),
                         ("policy_census", "cases")):
            mut = copy.deepcopy(m.EXPECTED)
            mut[key][sub] += 1
            r = m.run_checks(expected=mut, computed=COMPUTED)
            self.assertFalse(r["ok"])
            self.assertTrue(any(x["count"] == "%s.%s" % (key, sub) for x in r["mismatches"]))

    def test_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
