"""Tests for scripts/check_rational_circle_squares.py (finite order of rational matrices,
the Niven set, the rational circle, two rational squares, four squares).
FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import time
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_rational_circle_squares.py"

spec = importlib.util.spec_from_file_location("rational_circle_squares", SCRIPT)
rc = importlib.util.module_from_spec(spec)
sys.modules["rational_circle_squares"] = rc
spec.loader.exec_module(rc)

RESULTS = {r["case"]: r for r in rc.run_cases()}


class RationalCircleSquaresTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    # -- additional direct assertions
    def test_exponent_bounds(self):
        self.assertEqual([rc.exponent_bound(n) for n in (1, 2, 3, 4)], [2, 12, 12, 120])

    def test_charpoly_methods_agree(self):
        for _, M, _ in rc.FINITE_FIXTURES + rc.INFINITE_FIXTURES:
            F = rc._square_matrix(M)
            self.assertEqual(rc.charpoly_fl(F), rc.charpoly_interp(F))

    def test_pythagorean_rotation_has_no_order_up_to_bound(self):
        M = rc._square_matrix(rc.INFINITE_FIXTURES[0][1])
        for d in range(1, 121):
            self.assertNotEqual(rc.mat_pow(M, d), rc.eye(2))

    def test_obstruction_matches_lean_instances(self):
        self.assertEqual(rc.two_rational_squares(Fraction(3)), {"verdict": "OBSTRUCTED", "prime": 3})
        self.assertEqual(rc.two_rational_squares(Fraction(1, 3)), {"verdict": "OBSTRUCTED", "prime": 3})

    def test_seven_needs_four_squares(self):
        self.assertEqual(rc.four_squares(7), (2, 1, 1, 1))
        self.assertFalse(rc.three_squares(7))

    def test_rotation_six_entries(self):
        R = rc.rotation(6)
        self.assertEqual(R[0], [Fraction(2, 3), Fraction(-1, 3), Fraction(2, 3)])

    def test_unitary_normalisation_of_hadamard(self):
        cert = rc.unitary_normalisation([[1, 1], [1, -1]])
        self.assertEqual(cert["c"], (Fraction(1), Fraction(1)))
        self.assertEqual(cert["U"][0][0], (Fraction(1, 2), Fraction(-1, 2)))

    def test_refusals_raise_refusal_type(self):
        with self.assertRaises(rc.Refusal):
            rc.verify_order([[0, -1], [1, 0]], {"verdict": "FINITE", "order": 3})

    # -- script as a whole
    def test_script_exit_and_summary(self):
        t = time.monotonic()
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("69/69 cases ok (39 valid accepted, 30 adversarial refused) "
                      "FINITE_COMPUTATION: PASS", p.stdout)
        self.assertLess(time.monotonic() - t, 20)

    def test_script_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0)
        rep = json.loads(p.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(rep["label"], "FINITE_COMPUTATION")
        self.assertEqual(len(rep["cases"]), 69)

    def test_source_text_has_no_floats(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", src)


def _add(name):
    def t(self):
        self.case_ok(name)
    setattr(RationalCircleSquaresTests, "test_" + name.replace(":", "_").replace("/", "_"), t)


for _name in RESULTS:
    _add(_name)

if __name__ == "__main__":
    unittest.main()
