"""Tests for scripts/check_spanning_forest_phi1.py. FINITE_COMPUTATION, PFP@8050c66."""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_spanning_forest_phi1.py"
spec = importlib.util.spec_from_file_location("check_spanning_forest_phi1", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

COMPUTED = m.compute()
RESULT = m.run_checks(computed=COMPUTED)


class SpanningForestPhi1Tests(unittest.TestCase):
    def test_pass(self) -> None:
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])

    def test_triangle_value(self) -> None:
        # claims 1, 1, 1 on (0,1), (1,2), (0,2): the cycle sum is 1 + 1 - 1 = 1, so Phi_1 = 1
        v, e = [0, 1, 2], [(0, 1), (1, 2), (0, 2)]
        value, pot, parts = m.oracle(v, e, [1, 1, 1], {x: Fraction(1) for x in e})
        self.assertEqual(value, 1)
        self.assertEqual(m.defect(e, [1, 1, 1], {x: Fraction(1) for x in e}, pot), 1)

    def test_against_reference_solver(self) -> None:
        FiniteComplex, Accepted, exact_quotient_l1, _ = m.load_reference()
        v, e = [0, 1, 2, 3], [(0, 1), (1, 2), (0, 2), (3, 2)]
        w = [1, 2, 3, 1]
        c = {(0, 1): Fraction(1), (1, 2): Fraction(1), (0, 2): Fraction(5), (3, 2): Fraction(1, 2)}
        ref = exact_quotient_l1(FiniteComplex(vertices=tuple(v), edges=tuple(e)),
                                [c[x] for x in e], [Fraction(x) for x in w])
        self.assertIsInstance(ref, Accepted)
        self.assertEqual(m.oracle(v, e, w, c)[0], ref.value.value)

    def test_corrupted_reference_claim_refused_by_pipeline(self) -> None:
        ref = m.load_reference()
        v, e = [0, 1, 2], [(0, 1), (1, 2), (0, 2)]
        c = {x: Fraction(1) for x in e}
        self.assertEqual(m.differential(ref, v, e, [1, 1, 1], c)[0], 1)
        shifted = dict(c)
        shifted[(0, 2)] = Fraction(2)
        with self.assertRaises(m.Refusal) as ctx:
            m.differential(ref, v, e, [1, 1, 1], c, reference_claims=shifted)
        self.assertEqual(ctx.exception.code, "R_ORACLE_DISAGREES")

    def test_isolated_vertices_and_components(self) -> None:
        v, e = [0, 1, 2, 3, 4], [(0, 1), (1, 2), (0, 2), (3, 4)]
        c = {(0, 1): Fraction(1), (1, 2): Fraction(1), (0, 2): Fraction(1), (3, 4): Fraction(7)}
        value, _, parts = m.oracle(v, e, [1, 1, 1, 5], c)
        self.assertEqual(value, 1)
        self.assertEqual(sorted(parts), [0, 1])

    def test_refusals(self) -> None:
        for row in RESULT["results"]["refusals"]:
            self.assertEqual(row["raised"], row["expected"], row["name"])

    def test_mutated_expectation_fails(self) -> None:
        mut = copy.deepcopy(m.EXPECTED)
        mut["positive_value"] += 1
        r = m.run_checks(expected=mut, computed=COMPUTED)
        self.assertFalse(r["ok"])
        self.assertTrue(any(x["count"] == "positive_value" for x in r["mismatches"]))

    def test_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
