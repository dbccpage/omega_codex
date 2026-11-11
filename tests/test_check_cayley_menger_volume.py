"""Tests for scripts/check_cayley_menger_volume.py. FINITE_COMPUTATION, PFP@8050c66."""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_cayley_menger_volume.py"
spec = importlib.util.spec_from_file_location("check_cayley_menger_volume", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RESULT = m.run_checks()


class CayleyMengerTests(unittest.TestCase):
    def test_pass(self) -> None:
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])

    def test_regular_values(self) -> None:
        a = m.admit_simplex(5, m.REGULAR)
        self.assertEqual(a["det"], -5)
        self.assertEqual(a["volume_squared"], Fraction(5, 9216))
        self.assertEqual(a["minors"], [1, Fraction(3, 4), Fraction(1, 2), Fraction(5, 16)])

    def test_two_determinant_paths(self) -> None:
        mat = m.cm_matrix(5, m.REGULAR)
        self.assertEqual(m.det_gauss(mat), m.det_leibniz(mat))
        self.assertEqual(m.det_leibniz(m.cm_matrix(4, m.CORNER)), 8)

    def test_atlas_fixtures(self) -> None:
        self.assertEqual(RESULT["results"]["atlas"], {"regular": -5, "orthogonal": -16, "flattened": 0})

    def test_refusals(self) -> None:
        for row in RESULT["results"]["refusals"]:
            self.assertEqual(row["raised"], row["expected"], row["name"])
        collapsed = dict(m.REGULAR)
        collapsed[(0, 1)] = Fraction(0)
        with self.assertRaises(m.Refusal) as c:
            m.admit_simplex(5, collapsed)
        self.assertEqual(c.exception.code, "R_GRAM_NOT_POSITIVE")
        with self.assertRaises(m.Refusal) as c:
            m.admit_simplex(5, m.sign_only_table())
        self.assertEqual(c.exception.code, "R_GRAM_NOT_POSITIVE")
        self.assertLess(m.cm_det(5, m.sign_only_table()), 0)

    def test_atlas_text_without_fixture_fails(self) -> None:
        r = m.run_checks(atlas_text="namespace Empty")
        self.assertFalse(r["ok"])
        self.assertEqual(r["mismatches"][0]["got"], "R_ATLAS_FIXTURE")

    def test_mutated_expectation_fails(self) -> None:
        mut = copy.deepcopy(m.EXPECTED)
        mut["regular"]["det"] = "3"
        r = m.run_checks(expected=mut)
        self.assertFalse(r["ok"])
        self.assertTrue(any(x["count"] == "regular" for x in r["mismatches"]))

    def test_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
