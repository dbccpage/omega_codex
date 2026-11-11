"""Tests for scripts/check_relative_holonomy_bridge.py. FINITE_COMPUTATION at the stated bounds."""
from __future__ import annotations

import importlib.util
import io
import itertools
import unittest
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_relative_holonomy_bridge.py"
LEAN = ROOT / "lean4/WitnessedDifference/RelativeHolonomyBridge.lean"
spec = importlib.util.spec_from_file_location("check_relative_holonomy_bridge", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RES = m.run_checks()


def span_cost(ks, n):
    """Independent rule for the minimum cost: for fixed lifts the best common value is a
    median, so the cost of three labels is max - min; the shortest window that holds one
    lift of each residue uses lifts in 0..1."""
    rs = [k % n for k in ks]
    return min(max(xs) - min(xs)
               for s in itertools.product((0, 1), repeat=3)
               for xs in [[r + n * t for r, t in zip(rs, s)]])


def sorted_gap_cost(ks, n):
    """Second independent rule: sort the residues and take n minus the largest gap."""
    pts = sorted(k % n for k in ks)
    return n - max(pts[1] - pts[0], pts[2] - pts[1], pts[0] + n - pts[2])


COS6 = [Fraction(1), Fraction(1, 2), Fraction(-1, 2), Fraction(-1), Fraction(-1, 2),
        Fraction(1, 2)]


def cosine_intensity6(d1, d2):
    """|1 + u^d1 + u^d2|^2 = 3 + 2 (cos d1 + cos d2 + cos (d2 - d1)), u a sixth root."""
    return 3 + 2 * (COS6[d1 % 6] + COS6[d2 % 6] + COS6[(d2 - d1) % 6])


class T(unittest.TestCase):
    def test_overall(self):
        self.assertTrue(RES["ok"], RES["mismatches"])
        self.assertEqual(RES["label"], "FINITE_COMPUTATION")

    def test_counts_match_expected(self):
        for k, v in m.EXPECTED.items():
            self.assertEqual(RES[k], v, k)

    def test_gap_formula_against_two_independent_rules(self):
        for n in range(1, 13):
            for d1 in range(n):
                for d2 in range(n):
                    want = span_cost((0, d1, d2), n)
                    self.assertEqual(m.gap_cost(n, d1, d2), want, (n, d1, d2))
                    self.assertEqual(sorted_gap_cost((0, d1, d2), n), want, (n, d1, d2))
                    self.assertEqual(m.lifted_cost_search((0, d1, d2), n, [0]), want)

    def test_gap_formula_is_a_lower_bound_and_not_the_minimum_outside_the_range(self):
        above = below = 0
        for d1 in range(-6, 12):
            for d2 in range(-6, 12):
                true_min = span_cost((0, d1, d2), 6)
                g = m.gap_cost(6, d1, d2)
                above += g > true_min
                below += g < true_min
                if 0 <= d1 < 6 and 0 <= d2 < 6:
                    self.assertEqual(g, true_min)
        self.assertEqual(above, 0)
        self.assertEqual(below, m.EXPECTED["order6_wide_formula_below_minimum"])
        # the named point of the third refused claim
        self.assertEqual((m.gap_cost(6, 3, 9), span_cost((0, 3, 9), 6)), (0, 3))

    def test_relative_holonomy_is_the_pair_of_differences_modulo_six(self):
        image = set()
        for k in itertools.product(range(12), repeat=3):
            h = m.rel_hol6(k)
            self.assertEqual(h, ((k[1] - k[0]) % 6, (k[2] - k[0]) % 6))
            image.add(h)
        self.assertEqual(image, {(a, b) for a in range(6) for b in range(6)})
        # unchanged by a common shift and by whole turns on single edges
        for k in itertools.product(range(6), repeat=3):
            for s in range(1, 7):
                self.assertEqual(m.rel_hol6(tuple(x + s for x in k)), m.rel_hol6(k))
            self.assertEqual(m.rel_hol6((k[0] + 6, k[1], k[2] + 12)), m.rel_hol6(k))

    def test_fibres_are_the_orbits_of_a_common_shift(self):
        fibres = {}
        for k in itertools.product(range(6), repeat=3):
            fibres.setdefault(m.rel_hol6(k), set()).add(k)
        self.assertEqual(len(fibres), 36)
        for h, members in fibres.items():
            self.assertEqual(len(members), 6, h)
            base = (0, h[0], h[1])
            self.assertEqual(members, {tuple((x + s) % 6 for x in base) for s in range(6)})
        self.assertEqual(RES["order6_fibre_vs_orbit_disagreements"], 0)
        self.assertEqual(RES["order6_residue_triple_pairs"], 216 * 216)

    def test_table_against_cosines_and_the_span_rule(self):
        rows = {}
        for d1 in range(6):
            for d2 in range(6):
                i = cosine_intensity6(d1, d2)
                self.assertEqual(i.denominator, 1)
                self.assertEqual(Fraction(m.intensity6((0, d1, d2))), i)
                key = (span_cost((0, d1, d2), 6), int(i))
                rows[key] = rows.get(key, 0) + 1
        table = [[c, i, n] for (c, i), n in sorted(rows.items())]
        self.assertEqual(table, m.EXPECTED["order6_table"])
        self.assertEqual(sum(r[2] for r in table), 36)
        # the cost is a function of the intensity; the intensity is one except at cost 2
        self.assertEqual({r[1]: r[0] for r in table}, {9: 0, 7: 1, 4: 2, 3: 2, 1: 3, 0: 4})
        by_cost = {}
        for c, i, _ in table:
            by_cost.setdefault(c, set()).add(i)
        self.assertEqual({c: v for c, v in by_cost.items() if len(v) > 1}, {2: {3, 4}})

    def test_cyclotomic_arithmetic(self):
        self.assertEqual(m.cyclotomic(1), [-1, 1])
        self.assertEqual(m.cyclotomic(6), [1, -1, 1])
        self.assertEqual(m.cyclotomic(12), [1, 0, -1, 0, 1])
        self.assertEqual(m.cyclotomic(24), [1, 0, 0, 0, -1, 0, 0, 0, 1])
        for n in range(1, 25):
            phi = sum(1 for k in range(1, n + 1) if all(k % p or n % p for p in range(2, n + 1)))
            self.assertEqual(len(m.cyclotomic(n)) - 1, phi, n)
            # x^n = 1 modulo the n-th cyclotomic polynomial
            self.assertEqual(m.reduce_mod([-1] + [0] * (n - 1) + [1], m.cyclotomic(n)),
                             tuple([0] * phi), n)
        # order 6: the cyclotomic intensity is the Eisenstein integer of the Lean carrier
        for d1 in range(6):
            for d2 in range(6):
                self.assertEqual(m.intensity_cyclotomic((0, d1, d2), 6),
                                 (m.intensity6((0, d1, d2)), 0))

    def test_order_24_pair(self):
        # 3 + 2 (cos 0 + cos 120 + cos 120) = 3 and 3 + 2 (cos 45 + cos 135 + cos 90) = 3
        three = (3, 0, 0, 0, 0, 0, 0, 0)
        self.assertEqual(m.intensity_cyclotomic((0, 0, 8), 24), three)
        self.assertEqual(m.intensity_cyclotomic((0, 3, 9), 24), three)
        self.assertEqual((span_cost((0, 0, 8), 24), span_cost((0, 3, 9), 24)), (8, 9))
        self.assertEqual(RES["orders_cost_not_a_function_of_intensity"], [24])

    def test_readout_statements_on_named_pairs(self):
        p = ((3, 4), (5, 0))
        (w1, w2), mx, qd = m.readouts(p)
        self.assertEqual(((w1, w2), mx, qd), ((25, 25), 80, 90))
        self.assertEqual(m.rel(p), (15, -20))
        self.assertEqual(((mx - w1 - w2) // 2, (w1 + w2 - qd) // 2), m.rel(p))
        self.assertEqual(15 * 15 + 20 * 20, 25 * 25)
        self.assertTrue(m.coherent(w1, w2, mx, qd))
        # refused tuple: 0^2 + (-1)^2 is not 4; and no pair of units has these readouts
        self.assertFalse(m.coherent(1, 1, 2, 3))
        self.assertEqual(RES["unit_pairs_with_readouts_1_1_2_3"], 0)
        # a tuple that the identity accepts and a pair produces
        self.assertEqual(m.readouts(((1, 0), (0, -1))), ((1, 1), 2, 4))
        # a tuple that the identity accepts and no pair produces: 3 is not a^2 + b^2
        self.assertTrue(m.coherent(3, 3, 12, 6))
        self.assertFalse(any(a * a + b * b == 3 for a in range(-2, 3) for b in range(-2, 3)))

    def test_fixed_lift_minima(self):
        for labels, want in (([6, 0, 2], 6), ([6, 1, 2], 5)):
            med = sorted(labels)[1]
            self.assertEqual(sum(abs(x - med) for x in labels), want)
            self.assertEqual(m.fixed_lift_minimum(labels, [0]), want)
        self.assertEqual(RES["fixed_lift_minima_first_phase_one_turn"], [6, 5])

    def test_definitions_agree_with_the_lean_source(self):
        src = LEAN.read_text(encoding="utf-8")
        for line in (
            "  max (max (min d1 d2) (max d1 d2 - min d1 d2)) (N - max d1 d2)\n",
            "def gapCostN (N d1 d2 : Int) : Int := N - largestGap N d1 d2\n",
            "  (⟨(k.2.1 + 6 - k.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩,\n",
            "   ⟨(k.2.2 + 6 - k.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩)\n",
            "abbrev RelativeHolonomy6 := Fin 6 × Fin 6\n",
            "      ∃ s : Int, ((k'.1 : Int) - k.1 - s) % 6 = 0 ∧ ((k'.2.1 : Int) - k.2.1 - s) % 6 = 0 ∧\n",
            "def hCost (h : RelativeHolonomy6) : Int := gapCostN 6 h.1.val h.2.val\n",
            "def hIntensity (h : RelativeHolonomy6) : Int := intensity3 (0, h.1.val, h.2.val)\n",
            "    (hCost (relHol6 k) = 0 ∧ intensity3 k = 9) ∨\n",
            "    (hCost (relHol6 k) = 1 ∧ intensity3 k = 7) ∨\n",
            "    (hCost (relHol6 k) = 2 ∧ (intensity3 k = 3 ∨ intensity3 k = 4)) ∨\n",
            "    (hCost (relHol6 k) = 3 ∧ intensity3 k = 1) ∨\n",
            "    (hCost (relHol6 k) = 4 ∧ intensity3 k = 0) := by\n",
        ):
            self.assertEqual(src.count(line), 1, line)

    def test_negatives(self):
        self.assertTrue(RES["negatives_refused"])
        self.assertEqual(RES["refused_claims"], 11)
        self.assertNotEqual(m.gap_cost_without_wrap(6, 0, 0), 0)
        self.assertEqual(m.lifted_cost_search((0, 0, 2), 6, [0], lift=3), 1)
        self.assertTrue(m.is_function([(1, "a"), (2, "a"), (1, "a")]))
        self.assertFalse(m.is_function([(1, "a"), (1, "b")]))

    def test_main(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = m.main()
        out = buf.getvalue()
        self.assertEqual(rc, 0)
        self.assertIn("PASS", out)
        self.assertIn("FINITE_COMPUTATION", out)

    def test_mutation(self):
        for key in ("gap_formula_vs_search_disagreements", "order6_classes", "order6_table",
                    "order6_fibre_vs_orbit_disagreements",
                    "orders_cost_not_a_function_of_intensity", "order24_named_pair",
                    "halved_decoder_disagreements", "tuple_3_3_12_6",
                    "fixed_lift_minima_first_phase_one_turn", "refused_claims"):
            mut = dict(m.EXPECTED)
            mut[key] = mut[key] + 1 if isinstance(mut[key], int) else mut[key] + [0]
            r = m.run_checks(expected=mut)
            self.assertFalse(r["ok"])
            self.assertIn(key, [x["count"] for x in r["mismatches"]])


if __name__ == "__main__":
    unittest.main()
