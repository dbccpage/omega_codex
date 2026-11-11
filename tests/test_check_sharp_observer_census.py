"""Tests for scripts/check_sharp_observer_census.py (sharp-observer census, knowledge census
and window-distinct colouring constructor). FINITE_COMPUTATION at the stated bounds only."""
from __future__ import annotations

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_sharp_observer_census.py"

spec = importlib.util.spec_from_file_location("check_sharp_observer_census", SCRIPT)
cso = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cso)

COUNTS, CAP, FORCED = cso.compute()


class ControlTests(unittest.TestCase):
    def test_controls(self):
        for name, ok in cso.control_two_points().items():
            self.assertTrue(ok, name)

    def test_hand_values(self):
        self.assertEqual(COUNTS["absolute_D4_m2_absolute"], 24)  # 4! bijections onto 2-bit codes
        self.assertEqual(COUNTS["absolute_D4_m2_cases"], 256)
        self.assertEqual(cso.build_colouring(3, 0), [0, 0, 1, 2])

    def test_capacity_lengths_and_thresholds(self):
        self.assertEqual(len(CAP), 12)
        for key, row in CAP.items():
            self.assertTrue(row["ok"], key)
            self.assertEqual(row["length"] + 1, row["threshold"], key)
            self.assertTrue(row["cycle_windows_distinct"], key)
        self.assertEqual(CAP["2,2"]["length"], 37)
        self.assertEqual(CAP["4,2"]["length"], 1029)


class NegativeTests(unittest.TestCase):
    def test_repeated_window_refused(self):
        refused, repeats = cso.negative_repeated_window()
        self.assertTrue(refused)
        self.assertEqual(repeats, 1)
        self.assertFalse(cso.colouring_ok([0, 0, 0], 2, 0))

    def test_one_past_threshold_refused(self):
        for key, row in CAP.items():
            self.assertTrue(row["one_past_refused"], key)

    def test_non_absolute_refused(self):
        refused, wrong_accepts = cso.negative_absolute()
        self.assertTrue(refused)
        self.assertTrue(wrong_accepts)  # the wrong criterion disagrees on the named instance
        self.assertFalse(cso.is_absolute(3, (0b001,)))

    def test_forced_collision(self):
        for key, row in FORCED.items():
            self.assertEqual(row["window_distinct"], 0, key)


class CountTests(unittest.TestCase):
    def test_every_count_matches_expected(self):
        self.assertEqual(set(COUNTS), set(cso.EXPECTED))
        for name, value in cso.EXPECTED.items():
            self.assertEqual(COUNTS[name], value, name)

    def test_legacy_numbers(self):
        self.assertEqual(COUNTS["sufficiency_D3_m1_sufficient_not_sharp"], 18)
        self.assertEqual(COUNTS["sufficiency_D3_m2_sufficient_not_sharp"], 612)
        self.assertEqual(COUNTS["sufficiency_D4_m2_sufficient_not_sharp"], 11664)
        self.assertEqual(COUNTS["sufficiency_D4_m2_consistent_not_sufficient"], 11664)
        self.assertEqual(COUNTS["partition_D4_m2_sharp_pairs"], 108928)
        self.assertEqual(COUNTS["partition_D4_m2_same_partition_pairs"], 5056)

    def test_no_disagreement_counts(self):
        for name, v in COUNTS.items():
            if name.endswith(("violations", "disagree", "observer_differs", "member_unknown")):
                self.assertEqual(v, 0, name)


class EndToEnd(unittest.TestCase):
    def test_main(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = cso.main([])
        out = buf.getvalue()
        self.assertEqual(code, 0)
        self.assertIn("PASS", out)
        self.assertIn("FINITE_COMPUTATION", out)


class MutationTests(unittest.TestCase):
    def _mutate(self, name):
        mutated = dict(cso.EXPECTED)
        mutated[name] += 1
        res = cso.run_checks(expected=mutated)
        self.assertFalse(res["ok"])
        self.assertIn(name, [m["count"] for m in res["mismatches"]])

    def test_mutations(self):
        for name in ("sufficiency_D4_m2_sufficient_not_sharp", "absolute_D4_m2_absolute",
                     "knowledge_D3_all27_known", "capacity_windows_total"):
            self._mutate(name)


if __name__ == "__main__":
    unittest.main()
