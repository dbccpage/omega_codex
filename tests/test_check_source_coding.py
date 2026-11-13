"""Tests for scripts/check_source_coding.py. FINITE_COMPUTATION at the stated bounds."""
from __future__ import annotations

import importlib.util
import itertools
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_source_coding.py"
spec = importlib.util.spec_from_file_location("check_source_coding", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RES = m.run()


def antichains(depth):
    """Independent rule: the prefix-free sets of words of length at most `depth`, built by
    splitting on the first bit."""
    if depth == 0:
        return [[], [()]]
    below = antichains(depth - 1)
    out = [[()]]
    for left in below:
        for right in below:
            out.append([(0,) + w for w in left] + [(1,) + w for w in right])
    return out


class T(unittest.TestCase):
    def test_verdict(self):
        self.assertEqual(RES["verdict"], "PASS")
        self.assertEqual(RES["failures"], {})

    def test_counts(self):
        self.assertEqual(RES["prefix_free_codes_by_level"],
                         {"0": 2, "1": 5, "2": 26, "3": 677})
        self.assertEqual(RES["prefix_free_codes_with_kraft_above_bound"], 0)
        self.assertEqual(RES["canonical_code_cases"],
                         3 * sum(RES["feasible_length_multisets_by_level"].values()))
        self.assertEqual(RES["shannon_sources"], sum(5 ** k for k in range(1, 6)))
        self.assertEqual(RES["shannon_table_cases"], 64 * 65 // 2)
        self.assertEqual(RES["sources_compared_with_least_cost"],
                         sum(4 ** k for k in range(1, 5)))
        self.assertEqual(RES["floor_cases_feasible"] + RES["floor_fails_on_infeasible_lengths"]
                         + RES["floor_holds_on_infeasible_lengths"],
                         sum(16 ** k for k in range(1, 5)))
        self.assertEqual(RES["floor_failures_feasible"], 0)
        self.assertGreater(RES["floor_fails_on_infeasible_lengths"], 0)

    def test_negative_cases_refused(self):
        self.assertEqual(set(RES["negative_cases"].values()), {"REFUSED"})

    def test_fixture_numbers(self):
        f = RES["fixtures"]
        self.assertEqual(f["dyadic_sides"], [4 ** 4, 2 ** 6 * 4])
        self.assertEqual(f["three_one_sides"], [256, 864])
        self.assertEqual(f["three_one_upper"], 4096)
        self.assertEqual(f["three_one_code_0_1_cost"], 4)
        self.assertEqual(f["lengths_1_1_2_sides"], [256, 128])
        self.assertEqual(f["uniform_eight_sides"], [8 ** 8, 2 ** 24])
        self.assertEqual(8 ** 8, 2 ** 24)

    def test_prefix_free_sets_against_first_bit_split(self):
        for level in (0, 1, 2, 3):
            built = {frozenset(c) for c in antichains(level)}
            found = {frozenset(c) for c in m.prefix_free_codes(level, m.is_prefix_free)}
            self.assertEqual(built, found, level)

    def test_kraft_at_level_four_by_first_bit_split(self):
        """One level beyond the script's enumeration, on a sample of the 458330 codes."""
        codes = antichains(4)
        self.assertEqual(len(codes), 677 ** 2 + 1)
        for code in codes[::97]:
            self.assertTrue(m.is_prefix_free(code))
            self.assertLessEqual(m.kraft(4, [len(w) for w in code]), 16)

    def test_canonical_code_is_big_endian_blocks(self):
        built = m.canonical_code(3, [("x", 3), ("y", 1), ("z", 3), ("w", 2)])
        self.assertEqual(built, [("y", (0,)), ("w", (1, 0)), ("x", (1, 1, 0)), ("z", (1, 1, 1))])
        self.assertEqual(m.canonical_code(0, [("only", 0)]), [("only", ())])

    def test_canonical_code_on_infeasible_lengths_is_not_prefix_free(self):
        for ls in m.multisets(range(4), 9):
            if ls and not m.kraft_feasible(3, ls):
                words = [w for _, w in m.canonical_code(3, list(enumerate(ls)))]
                self.assertFalse(m.is_prefix_free(words)
                                 and [len(w) for w in words] == sorted(ls), ls)

    def test_floor_in_fraction_form(self):
        """Independent rule: prod (n / (n_i 2^l_i))^n_i <= 1 as an exact fraction."""
        for counts in itertools.product((1, 2, 3), repeat=3):
            n = sum(counts)
            for lengths in itertools.product((0, 1, 2, 3), repeat=3):
                ratio = Fraction(1)
                for c, l in zip(counts, lengths):
                    ratio *= Fraction(n, c * 2 ** l) ** c
                left, right = m.floor_sides(counts, lengths)
                self.assertEqual(ratio <= 1, left <= right)
                if m.kraft_feasible(3, lengths):
                    self.assertLessEqual(ratio, 1)

    def test_shannon_length_small_table(self):
        self.assertEqual([m.shannon_length(8, k) for k in range(1, 9)], [3, 2, 2, 1, 1, 1, 1, 0])
        self.assertEqual(m.shannon_length(1, 1), 0)
        self.assertEqual(m.shannon_length(5, 1), 3)

    # Mutations: a wrong predicate must turn the verdict.

    def test_mutant_prefix_free_allows_a_word_twice(self):
        def wrong(code):
            return not any(i != j and code[i] != code[j] and m.is_prefix(code[i], code[j])
                           for i in range(len(code)) for j in range(len(code)))
        res = m.run(prefix_free=wrong)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("word_listed_twice", res["failures"])
        self.assertEqual(res["negative_cases"]["a_word_may_be_listed_twice"], "NOT REFUSED")

    def test_mutant_prefix_free_ignores_the_empty_word(self):
        def wrong(code):
            return m.is_prefix_free([w for w in code if w])
        res = m.run(prefix_free=wrong)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("kraft", res["failures"])
        self.assertIn("prefix_free_code_count", res["failures"])

    def test_mutant_prefix_free_never_compares_the_word_0(self):
        """The word 0 is left out of the comparison, so 0 and 01 pass together."""
        def wrong(code):
            return m.is_prefix_free([w for w in code if w != (0,)])
        res = m.run(prefix_free=wrong)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("kraft", res["failures"])
        self.assertIn("decoding", res["failures"])
        self.assertIn("floor", res["failures"])

    def test_mutant_kraft_strict(self):
        def wrong(level, lengths):
            return all(l <= level for l in lengths) and m.kraft(level, lengths) < 2 ** level
        res = m.run(feasible=wrong)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("kraft_both_directions", res["failures"])
        self.assertIn("feasible_differs_from_fraction_form", res["failures"])

    def test_mutant_kraft_one_too_many(self):
        def wrong(level, lengths):
            return all(l <= level for l in lengths) and m.kraft(level, lengths) <= 2 ** level + 1
        res = m.run(feasible=wrong)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("canonical_code", res["failures"])
        self.assertIn("floor", res["failures"])

    def test_mutant_shannon_length_rounded_down(self):
        def wrong(total, count):
            l = 0
            while count * 2 ** (l + 1) <= total:
                l += 1
            return l
        res = m.run(sh_len=wrong)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertIn("shannon_lengths", res["failures"])
        self.assertGreater(res["shannon_lengths_infeasible"], 0)

    def test_mutant_shannon_length_one_more(self):
        res = m.run(sh_len=lambda total, count: m.shannon_length(total, count) + 1)
        self.assertEqual(res["verdict"], "FAIL")
        self.assertGreater(res["shannon_upper_bound_not_strict"], 0)

    def test_wrong_fixture_numbers_are_noticed(self):
        self.assertNotEqual(m.floor_sides((2, 1, 1), (1, 2, 2))[1], 2 ** 5 * 4)
        self.assertNotEqual(m.cost((3, 1), (1, 2)), 4)
        left, right = m.floor_sides((2, 1, 1), (1, 1, 2))
        self.assertGreater(left, right)
        self.assertFalse(m.kraft_feasible(2, [1, 1, 2]))


if __name__ == "__main__":
    unittest.main()
