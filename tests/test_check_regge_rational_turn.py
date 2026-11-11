"""Tests for scripts/check_regge_rational_turn.py. FINITE_COMPUTATION, PFP@8050c66."""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_regge_rational_turn.py"
spec = importlib.util.spec_from_file_location("check_regge_rational_turn", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RESULT = m.run_checks()


class ReggeRationalTurnTests(unittest.TestCase):
    def test_pass(self) -> None:
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])

    def test_five_and_six_triangles(self) -> None:
        self.assertEqual(m.decide(m.star(5))["deficits"][0]["deficit"], Fraction(1, 6))
        self.assertEqual(m.decide(m.star(6))["deficits"][0]["deficit"], 0)

    def test_niven_table_derived(self) -> None:
        derived, right = m.derived_turns()
        self.assertEqual(derived, m.PORTED_TURNS)
        self.assertEqual(right, (Fraction(0), Fraction(1, 4)))

    def test_indefinite_gram_with_positive_det_refused(self) -> None:
        with self.assertRaises(m.Refusal) as c:
            m.decide(m.OWN_NEGATIVE)
        self.assertEqual(c.exception.code, "R005_INDEFINITE_GRAM")
        self.assertEqual(RESULT["results"]["own_negative"]["gram_det"], "13/1")

    def test_obtuse_angles_use_the_sign(self) -> None:
        self.assertEqual(m.decide(m.single_triangle(1, 1, 3, "2/3"))["deficits"][0]["deficit"],
                         Fraction(2, 3))
        self.assertEqual(m.decide(m.obtuse_star())["deficits"][0]["deficit"], 0)
        self.assertEqual(RESULT["results"]["obtuse"], {"120": "2/3", "135": "5/8", "150": "7/12"})
        with self.assertRaises(m.Refusal) as c:
            m.decide(m.single_triangle(1, 1, 3, "5/6"))
        self.assertEqual(c.exception.code, "R005_DEFICIT_MISMATCH")

    def test_collinear_triangle_refused_in_decide(self) -> None:
        with self.assertRaises(m.Refusal) as c:
            m.decide(m.single_triangle(1, 1, 4, "1/2"))
        self.assertEqual(c.exception.code, "R005_INDEFINITE_GRAM")

    def test_leading_minor_trap(self) -> None:
        trap = RESULT["results"]["trap"]
        self.assertTrue(trap["nonstrict_admits"])
        self.assertFalse(trap["strict_admits"])
        self.assertEqual(trap["value_on_e3"], -1)

    def test_refusals(self) -> None:
        for row in RESULT["results"]["refusals"]:
            self.assertEqual(row["raised"], row["expected"], row["name"])

    def test_mutated_ported_table_detected(self) -> None:
        saved = dict(m.PORTED_TURNS)
        try:
            m.PORTED_TURNS[(Fraction(1, 4), 1)] = Fraction(1, 5)
            r = m.run_checks()
            self.assertFalse(r["ok"])
            self.assertEqual(r["mismatches"][0]["got"], "R005_DEFICIT_MISMATCH")
            self.assertNotEqual(m.derived_turns()[0], m.PORTED_TURNS)
        finally:
            m.PORTED_TURNS.clear()
            m.PORTED_TURNS.update(saved)

    def test_mutated_expectation_fails(self) -> None:
        mut = copy.deepcopy(m.EXPECTED)
        mut["stars"]["5"]["deficit"] = "0/1"
        self.assertFalse(m.run_checks(expected=mut)["ok"])

    def test_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
