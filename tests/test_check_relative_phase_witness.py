"""Tests for scripts/check_relative_phase_witness.py. FINITE_COMPUTATION at the stated bounds."""
from __future__ import annotations

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_relative_phase_witness.py"
spec = importlib.util.spec_from_file_location("check_relative_phase_witness", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RES = m.run_checks()


class T(unittest.TestCase):
    def test_overall(self):
        self.assertTrue(RES["ok"], RES["mismatches"])
        self.assertEqual(RES["label"], "FINITE_COMPUTATION")

    def test_counts_match_expected(self):
        for k, v in m.EXPECTED.items():
            self.assertEqual(RES[k], v, k)

    def test_laws_on_named_pairs(self):
        p = ((3, 4), (5, 0))
        self.assertEqual(m.weights(p), (25, 25))
        self.assertEqual(m.rel(p), (15, -20))
        self.assertEqual(m.mix(p), 25 + 25 + 2 * 15)
        self.assertEqual(m.quad(p), 25 + 25 - 2 * (-20))
        q = ((3, -4), (5, 0))
        self.assertEqual((m.weights(q), m.mix(q)), (m.weights(p), m.mix(p)))
        self.assertEqual((m.quad(p), m.quad(q)), (90, 10))

    def test_negative_decoders_refused(self):
        rng = range(-1, 2)
        pts = [((a, b), (c, d)) for a in rng for b in rng for c in rng for d in rng]
        r3 = lambda t: (m.weights(t), m.mix(t), m.quad(t))
        self.assertFalse(m.decoder_exists(pts, m.weights, m.mix))
        self.assertFalse(m.decoder_exists(pts, lambda t: (m.weights(t), m.mix(t)), m.quad))
        self.assertFalse(m.decoder_exists(pts, r3, lambda t: t[0][0]))
        self.assertTrue(m.decoder_exists(pts, r3, m.rel))
        self.assertTrue(RES["negatives_refused"])

    def test_cyclotomic_arithmetic(self):
        # zeta^12 = 1, zeta^6 = -1, zeta + zeta^-1 squares to 3
        self.assertEqual(m.zeta12(12), m.ONE)
        self.assertEqual(m.zeta12(6), (-1, 0, 0, 0))
        root3 = m.cadd(m.zeta12(1), m.zeta12(11))
        self.assertEqual(m.cmul(root3, root3), (3, 0, 0, 0))
        # |1 + zeta^k|^2 for k = 0, 2, 3, 4, 6 are the integers 4, 3, 2, 1, 0
        self.assertEqual([m.intensity12((0, k))[0] for k in (0, 2, 3, 4, 6)], [4, 3, 2, 1, 0])

    def test_cost_against_independent_median_rule(self):
        # independent path: for fixed lifts the best common value is a median, so the cost
        # is max - min for three labels; then minimise over lifts in -2..2
        import itertools
        for n in (6, 12):
            for j in range(n):
                for k in range(n):
                    best = min(
                        max(xs) - min(xs)
                        for s in itertools.product(range(-2, 3), repeat=3)
                        for xs in [[0 + n * s[0], j + n * s[1], k + n * s[2]]]
                    )
                    t = [0]
                    self.assertEqual(m.lifted_cost_search((0, j, k), n, t), best, (n, j, k))
                    self.assertEqual(m.lifted_cost_closed((0, j, k), n), best, (n, j, k))

    def test_witness_triples(self):
        self.assertEqual(RES["witness_A"], [2, 3])
        self.assertEqual(RES["witness_B"], [2, 4])
        t = [0]
        self.assertFalse(m.verify_cost_claim((0, 0, 2), 6, 1, t))
        self.assertTrue(m.verify_cost_claim((0, 0, 2), 6, 1, t, lift=3))
        self.assertEqual(m.intensity6_eisenstein((0, 0, 2)), 3)
        self.assertEqual(m.intensity6_eisenstein((0, 1, 2)), 4)

    def test_fixed_lift_minima_differ_while_global_minima_agree(self):
        # the reading "equal minima under each fixed lift" is refused: first phase lifted
        # by one turn gives labels (6, 0, 2) and (6, 1, 2) with minima 6 and 5, by an
        # independent rule (the best common value of three labels is their median)
        self.assertEqual(RES["fixed_lift_minima_first_phase_one_turn"], [6, 5])
        for labels, want in (([6, 0, 2], 6), ([6, 1, 2], 5)):
            med = sorted(labels)[1]
            self.assertEqual(sum(abs(x - med) for x in labels), want)
            self.assertEqual(m.fixed_lift_minimum(labels, [0]), want)
        t = [0]
        self.assertEqual(m.lifted_cost_search((0, 0, 2), 6, t), 2)
        self.assertEqual(m.lifted_cost_search((0, 1, 2), 6, t), 2)
        self.assertEqual(RES["refused_claims"], 6)

    def test_three_readouts_do_not_fix_the_pair_up_to_units(self):
        p, q = ((5, 0), (5, 0)), ((3, 4), (3, 4))
        r3 = lambda t: (m.weights(t), m.mix(t), m.quad(t))
        self.assertEqual(r3(p), ((25, 25), 100, 50))
        self.assertEqual(r3(q), r3(p))
        self.assertEqual(m.rel(p), m.rel(q))
        units = ((1, 0), (0, 1), (-1, 0), (0, -1))
        self.assertNotIn(q, {(m.gmul(u, p[0]), m.gmul(u, p[1])) for u in units})
        self.assertEqual(RES["equal_readouts_outside_unit_orbit"], 1)

    def test_intensity_against_rational_cosines(self):
        # third path for order 6: |sum|^2 = 3 + 2 * sum of cos of pairwise differences,
        # with cos(k * 60 degrees) in {1, 1/2, -1/2, -1}
        cos6 = [Fraction(1), Fraction(1, 2), Fraction(-1, 2), Fraction(-1), Fraction(-1, 2),
                Fraction(1, 2)]
        for j in range(6):
            for k in range(6):
                val = 3 + 2 * (cos6[j % 6] + cos6[k % 6] + cos6[(k - j) % 6])
                self.assertEqual(Fraction(m.intensity6_eisenstein((0, j, k))), val, (j, k))

    def test_main(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = m.main()
        out = buf.getvalue()
        self.assertEqual(rc, 0)
        self.assertIn("PASS", out)
        self.assertIn("FINITE_COMPUTATION", out)

    def test_mutation(self):
        for key in ("weights_mix_fibres_quad_not_constant", "two_path_distinct_intensity",
                    "n12_distinct_intensity", "witness_B", "refused_claims",
                    "fixed_lift_minima_first_phase_one_turn"):
            mut = dict(m.EXPECTED)
            mut[key] = mut[key] + 1 if isinstance(mut[key], int) else [mut[key][0] + 1] + mut[key][1:]
            r = m.run_checks(expected=mut)
            self.assertFalse(r["ok"])
            self.assertIn(key, [x["count"] for x in r["mismatches"]])


if __name__ == "__main__":
    unittest.main()
