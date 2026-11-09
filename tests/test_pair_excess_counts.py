"""Tests for scripts/check_pair_excess_counts.py (seed 22/23/25 orbit and deciding-set check).

FINITE_COMPUTATION at reduced bounds; runs in well under 10 s.
"""
from __future__ import annotations

import ast
import importlib.util
import subprocess
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_pair_excess_counts.py"

spec = importlib.util.spec_from_file_location("pair_excess_counts", SCRIPT)
pec = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pec)

REDUCED = ["--max-t", "5", "--max-t3", "3", "--max-t23", "4", "--layer-rounds", "5"]


class PairExcessCountsTests(unittest.TestCase):
    def test_script_exits_zero_and_prints_bounds(self) -> None:
        start = time.monotonic()
        proc = subprocess.run([sys.executable, str(SCRIPT), *REDUCED],
                              capture_output=True, text=True, timeout=60)
        self.assertLess(time.monotonic() - start, 10.0)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("FINITE_COMPUTATION: bounds", proc.stdout)
        self.assertIn('"rounds_summed": 100', proc.stdout)
        self.assertTrue(proc.stdout.rstrip().endswith("PASS"))

    def test_summary_figures(self) -> None:
        s = pec.run_all_checks(max_t=5, max_t3=3, census_terms=5, layer_rounds=5, max_t23=4)
        self.assertEqual(s["failures"], [])
        self.assertEqual(s["label"], "FINITE_COMPUTATION")
        self.assertEqual(s["seed22"]["sum_rounds"], 31_391_855)
        self.assertEqual(s["seed23"]["sum_rounds"], 642_248)
        self.assertEqual(s["seed22"]["two_term"], [1, 4, 18, 44, 100, 180])
        self.assertEqual(s["seed23"]["two_term"], [1, 4, 11, 22, 37])
        c5 = s["seed25_census"]["5"]
        self.assertEqual(c5["triple_sets_up_to_writing"], 34)
        self.assertEqual(c5["orbits_by_size"]["6"], {"sets": 6, "deciding": 3})
        self.assertEqual(c5["labelled_by_size"]["6"], {"sets": 210, "deciding": 125})
        self.assertIn("no general rank criterion", s["not_claimed"])

    def test_two_zero_convention(self) -> None:
        self.assertEqual(pec.two22(0), 1)
        self.assertEqual(pec.brute22(2, 0), 1)
        self.assertEqual(pec.two22_closed_form_only(0), 0)
        self.assertEqual(pec.round_count(2, pec.two22), 3)
        self.assertEqual(pec.round_count(2, pec.two22_closed_form_only), 2)
        # dropping the convention changes the 100-round total by exactly one
        total_without = sum(pec.round_count(r, pec.two22_closed_form_only) for r in range(101))
        self.assertEqual(total_without, 31_391_854)

    def test_burnside_matches_listing_small(self) -> None:
        for n, tmax in ((1, 4), (2, 4), (3, 2)):
            self.assertEqual(pec.burnside22(n, tmax), [pec.brute22(n, t) for t in range(tmax + 1)])

    def test_wrong_closed_forms_are_detected(self) -> None:
        # a perturbed seed-23 formula disagrees with the listing
        wrong = [2 * t * t + t for t in range(5)]
        self.assertNotEqual(wrong, [pec.brute23(2, t) for t in range(5)])
        # the seed-22 formula is not the seed-23 count
        self.assertNotEqual([pec.two22(t) for t in range(1, 4)],
                            [pec.two23(t) for t in range(1, 4)])

    def test_two_triples_through_an_edge_do_not_decide_at_four_terms(self) -> None:
        all_rows = [pec.around(4, t) for t in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))]
        dec, wit = pec.decide_set(4, ((0, 1, 2), (0, 1, 3)), all_rows)
        self.assertFalse(dec)
        self.assertEqual(pec.dot(pec.around(4, (0, 1, 2)), wit), 0)
        self.assertTrue(any(pec.dot(r, wit) != 0 for r in all_rows))
        dec3, _ = pec.decide_set(4, ((0, 1, 2), (0, 1, 3), (0, 2, 3)), all_rows)
        self.assertTrue(dec3)

    def test_stdlib_only(self) -> None:
        tree = ast.parse(SCRIPT.read_text())
        mods = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                mods.update(a.name.split(".")[0] for a in node.names)
            elif isinstance(node, ast.ImportFrom):
                mods.add((node.module or "").split(".")[0])
        stdlib = set(getattr(sys, "stdlib_module_names", ())) | {"__future__"}
        self.assertTrue(mods <= stdlib, mods - stdlib)


if __name__ == "__main__":
    unittest.main()
