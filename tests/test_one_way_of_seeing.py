"""Unit tests for Slices S1-S8 (One Way of Seeing) Lean receipts, DAG nodes, and stdlib check script."""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]

spec_check = importlib.util.spec_from_file_location(
    "one_way_check", ROOT / "scripts/check_one_way_of_seeing.py"
)
one_way_check = importlib.util.module_from_spec(spec_check)
spec_check.loader.exec_module(one_way_check)


class OneWayOfSeeingTests(unittest.TestCase):
    def test_stdlib_checks_pass(self) -> None:
        summary = one_way_check.run_all_checks()
        self.assertTrue(summary["checked"])
        self.assertEqual(summary["chsh_ceiling_numerator"], 16)
        self.assertEqual(summary["counting_defect"], 4)
        self.assertEqual(summary["quartic_before_scaled"], 1348)
        self.assertEqual(summary["quartic_after"], 2402)
        self.assertEqual(summary["qs2_w1"], [137, 48])
        self.assertEqual(summary["qs2_w2"], [152, -48])
        self.assertEqual(summary["l1_isometry_count_2d"], 8)

    def test_five_receipts_exist_and_restrict_axioms(self) -> None:
        receipt_files = [
            "docs/wdp_counting_cost_verification.json",
            "docs/wdp_counting_failure_verification.json",
            "docs/wdp_readout_plurality_verification.json",
            "docs/wdp_bookkeeping_obstruction_verification.json",
            "docs/wdp_two_moves_verification.json",
        ]
        total_theorems = 0
        for rel in receipt_files:
            path = ROOT / rel
            self.assertTrue(path.is_file(), f"Missing receipt {rel}")
            data = json.loads(path.read_text(encoding="utf-8"))
            self.assertTrue(data["verified"])
            self.assertEqual(set(data["allowed_axioms"]), {"Quot.sound", "propext"})
            deps = data["dependencies"]
            self.assertEqual(data["theorems_checked"], len(deps))
            for thm, axioms in deps.items():
                self.assertTrue(
                    set(axioms).issubset({"Quot.sound", "propext"}),
                    f"Unexpected axioms on {thm}: {axioms}",
                )
            total_theorems += len(deps)
        self.assertEqual(total_theorems, 42)


if __name__ == "__main__":
    unittest.main()
