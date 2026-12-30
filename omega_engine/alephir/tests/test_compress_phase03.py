"""Phase 03 regressions for omega compression (Python mirror of the Rust
`phase03_compress_tests`): carrier key collisions, non-finite budgets and
integer repair cost.

AuthorityEffect: None.
"""
import math
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from aleph_ir.use_cases import omega_compress as OC


def _obstructed(budget):
    return OC.compress_under_demand(
        ["a", "b", "c"], {"a": 0, "b": 0, "c": 1}, {"tag": {"a": 0, "b": 0, "c": 1}},
        transitions={"step": {"a": "c", "b": "b", "c": "c"}},
        allow_repair=True, cost_budget=budget)


class TestCompressPhase03(unittest.TestCase):
    def test_carrier_string_key_collision_is_refused(self):
        r = OC.compress_under_demand([0, "0"], {0: 0, "0": 0}, {"d": {0: 0, "0": 1}})
        self.assertEqual(r.outcome, "REFUSED")
        self.assertEqual(r.witness["code"], "carrier-key-collision")

    def test_non_finite_and_negative_budgets_never_admit_repair(self):
        for bad in (math.nan, math.inf, -math.inf):
            r = _obstructed(bad)
            self.assertEqual(r.outcome, "REFUSED", bad)
            self.assertEqual(r.witness["code"], "invalid-cost-budget", bad)
            self.assertIsNone(r.repair_cost)
        self.assertEqual(_obstructed(-1.0).outcome, "REFUSED")
        self.assertEqual(_obstructed(0.5).outcome, "REFUSED")
        self.assertEqual(_obstructed(1.0).outcome, "REPAIRED_WITH_RESIDUAL")

    def test_repair_cost_is_exact_integer(self):
        r = _obstructed(None)
        self.assertIs(type(r.repair_cost), int)
        self.assertEqual(r.repair_cost, 1)


if __name__ == "__main__":
    unittest.main()
