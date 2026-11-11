import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "check_orbit_periodicity_census.py"
_spec = importlib.util.spec_from_file_location("check_orbit_periodicity_census", SCRIPT)
mod = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(mod)
RESULT = mod.run_checks()


class TestOrbitPeriodicityCensus(unittest.TestCase):
    def test_valid_control(self):
        self.assertTrue(mod.valid_control())

    def test_negative_halved_period(self):
        self.assertTrue(mod.refused_halved_period(RESULT["named_period2_run"]))
        self.assertTrue(mod.refused_halved_period(RESULT["named_period3_run"]))
        # a run whose claimed period is not halved is not refused: the refusal is not vacuous
        choice, start = RESULT["named_period2_run"]
        g = mod.function_table(choice, mod.OPS)
        tape = mod.realised_tape(choice, mod.OPS, start, mod.FUEL)
        self.assertTrue(mod.tape_repeats(tape, *mod.period_by_visit_map(g, start)))

    def test_negative_smaller_bound(self):
        self.assertTrue(mod.refuted_smaller_bound())
        pairs = mod.admissible_pairs(mod.cycle_map(4), 0, 4)
        self.assertIn((0, 4), pairs)
        self.assertIn((1, 4), pairs)
        self.assertNotIn((0, 2), pairs)
        self.assertTrue(all(i + k >= 4 for i, k in pairs))
        self.assertEqual(mod.period_by_visit_map(mod.cycle_map(4), 0), (0, 4))

    def test_cycle_and_chain(self):
        self.assertTrue(mod.cycle_and_chain_attain())

    def test_counts_against_expected(self):
        self.assertEqual(RESULT["mismatches"], [])
        for k, v in mod.EXPECTED.items():
            self.assertEqual(RESULT[k], v, k)
        self.assertEqual(RESULT["cost"], 16931)
        self.assertEqual(RESULT["tape_checked_runs_A"] + RESULT["tape_empty_runs_A"], 192)

    def test_two_methods_agree_on_small_map(self):
        g = (1, 2, 1, 3)[:3] + (3,)
        self.assertEqual(mod.period_by_visit_map(g, 0), mod.period_by_scan(g, 0, 4))

    def test_main_end_to_end(self):
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0)
        self.assertIn("PASS", p.stdout)
        self.assertIn("FINITE_COMPUTATION", p.stdout)

    def test_mutation(self):
        for key in ("runs_A", "largest_period_A", "largest_sum_B_n5"):
            mutated = dict(mod.EXPECTED)
            mutated[key] += 1
            r = mod.run_checks(expected=mutated)
            self.assertFalse(r["ok"])
            self.assertIn(key, [m["count"] for m in r["mismatches"]])


if __name__ == "__main__":
    unittest.main()
