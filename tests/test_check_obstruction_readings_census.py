"""Tests for scripts/check_obstruction_readings_census.py. FINITE_COMPUTATION at at most
3 terms; the M1/M2 census, the A-replace and A-perform closures, the written census.
"""
from __future__ import annotations

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_obstruction_readings_census.py"

spec = importlib.util.spec_from_file_location("check_obstruction_readings_census", SCRIPT)
oc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oc)

RESULT = oc.run_checks()


class ObstructionReadingsCensusTests(unittest.TestCase):
    def test_controls(self) -> None:
        for name, value in RESULT["controls"].items():
            self.assertTrue(value, name)

    def test_negative_cases_refused(self) -> None:
        self.assertEqual(
            set(RESULT["negative_cases"]),
            {"wrong_reading_disagrees", "corrupted_depth_refused", "census_refuses_wrong_reading"},
        )
        for name, value in RESULT["negative_cases"].items():
            self.assertTrue(value, name)

    def test_wrong_reading_in_census(self) -> None:
        wrong = oc.readings_census(2, second=oc.m3_wrong)
        self.assertGreater(wrong["disagree_loopfree"], 0)
        self.assertEqual(oc.readings_census(2)["disagree_loopfree"], 0)

    def test_loopy_witness_by_hand(self) -> None:
        loopy = oc.make(3, [(0, 0)], (0, 1))
        self.assertFalse(oc.m1(loopy, (oc.IDENTIFY, 1, 2)))
        self.assertTrue(oc.m2(loopy, (oc.IDENTIFY, 1, 2)))

    def test_counts_equal_expected(self) -> None:
        for key, value in oc.EXPECTED.items():
            self.assertEqual(RESULT["counts"][key], value, key)
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])

    def test_legacy_numbers(self) -> None:
        c = RESULT["counts"]
        self.assertEqual((c["replace_total"], c["perform_total"]), (201, 1188))
        self.assertEqual((c["written_named"], c["classes_named"]), (137, 109))
        self.assertEqual((c["written_nameless"], c["classes_nameless"]), (69, 20))
        self.assertEqual((c["term_exits"], c["round_unexpanded"]), (874, 400))
        self.assertEqual(c["m1m2_disagree_loopfree"], 0)
        self.assertGreater(c["m1m2_disagree_loopy"], 0)

    def test_end_to_end_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = oc.main([])
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())
        self.assertIn("FINITE_COMPUTATION", buf.getvalue())

    def test_mutation_names_the_count(self) -> None:
        for key in ("replace_total", "written_named", "m1m2_disagree_loopfree"):
            mutated = dict(oc.EXPECTED)
            mutated[key] += 1
            res = oc.run_checks(expected=mutated)
            self.assertFalse(res["ok"])
            self.assertIn(key, [m.get("count") for m in res["mismatches"]])


if __name__ == "__main__":
    unittest.main()
