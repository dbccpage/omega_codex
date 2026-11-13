"""Tests for scripts/check_succession_naturals.py. FINITE_COMPUTATION at the stated bounds."""
from __future__ import annotations

import importlib.util
import itertools
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_succession_naturals.py"
spec = importlib.util.spec_from_file_location("check_succession_naturals", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RES = m.run()


def plus_by_walking(t, steps=200):
    """Independent rule: walk n = 0, 1, 2, ... one step at a time, no table of powers."""
    out = set()
    b = t.origin
    image = list(range(t.k))
    for _ in range(steps):
        for a in range(t.k):
            if image[a] is not None:
                out.add((a, b, image[a]))
        b = t.step[b]
        if b is None:
            break
        image = [None if x is None else t.step[x] for x in image]
    return out


class T(unittest.TestCase):
    def test_verdict(self):
        self.assertEqual(RES["verdict"], "PASS")
        self.assertEqual(RES["failures"], {})

    def test_counts(self):
        self.assertEqual(RES["tables"], sum(k * (k + 1) ** k for k in m.SIZES))
        self.assertEqual(RES["total_tables"], sum(k * k ** k for k in m.SIZES))
        self.assertEqual(RES["tables_with_three_clauses_by_size"],
                         {"1": 1, "2": 2, "3": 6, "4": 24})
        self.assertEqual(RES["total_tables_with_three_clauses"], 0)
        self.assertEqual(RES["least_size_fresh_minimal_not_injective"], 2)
        self.assertEqual(RES["total_tables_fresh_minimal_not_injective_by_size"]["1"], 0)
        self.assertEqual(RES["nat_window_plus_triples"],
                         m.NAT_WINDOW * (m.NAT_WINDOW + 1) // 2)
        self.assertEqual(RES["histories"], 2 ** (m.HISTORY_LENGTH + 1) - 1)
        self.assertEqual(RES["count_maps_additive_and_single_to_one"], 1)
        self.assertGreater(RES["count_maps_additive_only"], 1)

    def test_negative_cases_refused(self):
        self.assertEqual(set(RES["negative_cases"].values()), {"REFUSED"})

    def test_plus_against_walking(self):
        for k in (1, 2, 3):
            for t in m.all_tables(k):
                self.assertEqual(m.plus_triples(t), plus_by_walking(t), (k, t.origin, t.step))
        for t in (m.bool_rho(), m.cycle(4), m.loop_swap(), m.two_chain_window(3)):
            self.assertEqual(m.plus_triples(t), plus_by_walking(t, 2000))

    def test_iterate_beyond_the_table_of_powers(self):
        t = m.cycle(2)
        self.assertEqual([t.iterate(n) for n in range(40)], [n % 3 for n in range(40)])
        rho = m.Table(4, 0, (1, 2, 3, 2))
        walked, x = [], 0
        for _ in range(60):
            walked.append(x)
            x = rho.step[x]
        self.assertEqual([rho.iterate(n) for n in range(60)], walked)

    def test_clauses_on_named_tables(self):
        nat = m.nat_window(5)
        self.assertTrue(m.is_injective(nat) and m.is_fresh(nat) and m.is_minimal(nat))
        self.assertTrue(m.iter_bijective(nat))
        self.assertFalse(m.iter_bijective(m.cycle(3)))
        self.assertFalse(m.is_minimal(m.two_chain_window(2)))
        self.assertFalse(m.is_coherent(m.loop_swap()))
        self.assertTrue(m.is_coherent(m.bool_rho()))

    def test_minimal_against_reached_set(self):
        for k in (1, 2, 3):
            for t in m.all_tables(k):
                self.assertEqual(m.is_minimal(t), m.reached(t) == set(range(k)))

    def test_only_the_three_clauses_together_give_a_window(self):
        """Each two of the clauses hold on some table of at most 3 elements whose iterate map
        is not a bijection onto the carrier."""
        seen = set()
        for k in (1, 2, 3):
            for t in m.all_tables(k):
                held = (m.is_injective(t), m.is_fresh(t), m.is_minimal(t))
                if sum(held) == 2:
                    self.assertFalse(m.iter_bijective(t))
                    seen.add(held)
        self.assertEqual(len(seen), 3)

    # Mutations: a wrong predicate or a wrong fixture must turn the verdict.

    def test_mutant_minimal_always_true(self):
        res = m.run(minimal=lambda t: True)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("bijective_exactly_under_three_clauses", res["failures"])
        self.assertIn("minimal_differs_from_reached_set", res["failures"])

    def test_mutant_injective_always_true(self):
        res = m.run(injective=lambda t: True)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("bijective_exactly_under_three_clauses", res["failures"])
        self.assertEqual(res["negative_cases"]["boolRho_is_injective"], "NOT REFUSED")

    def test_mutant_fresh_always_true(self):
        res = m.run(fresh=lambda t: True)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("only_origin_has_inverse", res["failures"])
        self.assertEqual(res["negative_cases"]["a_cycle_has_a_fresh_origin"], "NOT REFUSED")

    def test_mutant_fresh_as_origin_not_its_own_step(self):
        """A weaker reading of (O): only the origin's own step is compared with the origin."""
        res = m.run(fresh=lambda t: t.step[t.origin] != t.origin)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("bijective_exactly_under_three_clauses", res["failures"])

    def test_mutant_minimal_as_no_undefined_step(self):
        res = m.run(minimal=lambda t: t.total)
        self.assertEqual(res["verdict"], "FAIL")

    def _with(self, name, replacement):
        original = getattr(m, name)
        setattr(m, name, replacement)
        try:
            return m.run()
        finally:
            setattr(m, name, original)

    def test_mutant_plus_counts_one_step_too_many(self):
        def wrong(t):
            return {(a, b, t.step[c]) for a, b, c in plus_by_walking(t)
                    if t.step[c] is not None}
        res = self._with("plus_triples", wrong)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("right_identity", res["failures"])
        self.assertIn("nat_window", res["failures"])

    def test_mutant_fixture_boolrho_replaced_by_a_swap(self):
        res = self._with("bool_rho", lambda: m.Table(2, 0, (1, 0)))
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("boolRho", res["failures"])

    def test_mutant_two_chain_joined(self):
        def joined(w):
            return m.Table(2 * w, 0, [i + 1 if i + 1 < 2 * w else None for i in range(2 * w)])
        res = self._with("two_chain_window", joined)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("twoChain_window", res["failures"])

    def test_count_without_single_to_one_admits_other_maps(self):
        maps = m.count_maps(False)
        self.assertTrue(any(all(v == 0 for v in f.values()) for f in maps))
        self.assertTrue(any(f[("a",)] != f[("b",)] for f in maps))

    def test_forced_law_on_a_cycle(self):
        t = m.cycle(2)
        self.assertEqual(m.forced_law_failures(t), (1, 0))
        table = {(a, b): (a + b) % 3 for a, b in itertools.product(range(3), repeat=2)}
        self.assertTrue(all(table[(a, b)] == c for a, b, c in m.plus_triples(t)))


if __name__ == "__main__":
    unittest.main()
