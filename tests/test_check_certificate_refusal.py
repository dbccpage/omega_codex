"""Tests for scripts/check_certificate_refusal.py (cancellation certificate criterion
against an independent pairing search). FINITE_COMPUTATION on declared bounds.
"""
from __future__ import annotations

import importlib.util
import io
import itertools
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_certificate_refusal.py"

spec = importlib.util.spec_from_file_location("check_certificate_refusal", SCRIPT)
ccr = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ccr)

WEDGE = [-2, -2, -1, 2, 2, 2]


def all_lists(length):
    return [list(t) for t in itertools.product(ccr.VALUES, repeat=length)]


def disagreements(crit, lists, brute=ccr.brute_force):
    return [x for x in lists if crit(x) != brute(x)]


class CertificateRefusalTests(unittest.TestCase):
    def test_control_certificate_exhibited_and_verified(self) -> None:
        control = [3, -3, 1, 1, -2, 2, 0]
        found = ccr.find_certificate(control)
        self.assertIsNotNone(found)
        pairs, residual = found
        self.assertTrue(ccr.verify_certificate(control, pairs, residual))
        self.assertTrue(ccr.criterion(control))

    def test_refusal_two_one_one(self) -> None:
        self.assertEqual(sum([2, -1, -1]), 0)
        self.assertFalse(ccr.brute_force([2, -1, -1]))
        self.assertFalse(ccr.criterion([2, -1, -1]))

    def test_refusal_wedge(self) -> None:
        self.assertEqual(sum(WEDGE), 1)
        self.assertFalse(ccr.brute_force(WEDGE))
        self.assertFalse(ccr.criterion(WEDGE))

    def test_agreement_length_five(self) -> None:
        res = ccr.agreement_census(5)
        self.assertEqual(res["lists"], 3125)
        self.assertEqual(res["disagreements"], 0)
        self.assertEqual(res["certified"] + res["refused"], 3125)

    def test_agreement_length_six_matches_computed_split(self) -> None:
        res = ccr.agreement_census(6)
        self.assertEqual(res["lists"], 15625)
        self.assertEqual(res["disagreements"], 0)
        self.assertEqual(res["certified"] + res["refused"], 15625)

    def test_corrupted_certificate_rejected(self) -> None:
        control = [3, -3, 1, 1, -2, 2, 0]
        self.assertFalse(ccr.verify_certificate(control, [(3, -2), (-3, 2)], [1, 1, 0]))
        self.assertFalse(ccr.verify_certificate(control, [(3, -3)], [1, 1, -2, 2, 0]))
        self.assertFalse(ccr.verify_certificate([0, 0], [(0, 0)], []))
        self.assertFalse(ccr.verify_certificate([1, -1], [(1, -1)], [5]))

    def test_wrong_total_zero_criterion_disagrees(self) -> None:
        self.assertTrue(ccr.wrong_total_zero_or_single_signed([2, -1, -1]))
        self.assertFalse(ccr.brute_force([2, -1, -1]))
        self.assertTrue(disagreements(ccr.wrong_total_zero_or_single_signed, all_lists(5)))

    def test_wrong_any_side_criterion_disagrees(self) -> None:
        self.assertTrue(ccr.wrong_per_magnitude_any_side(WEDGE))
        self.assertFalse(ccr.brute_force(WEDGE))
        self.assertTrue(disagreements(ccr.wrong_per_magnitude_any_side, all_lists(5)))

    def test_mutant_strict_domination_caught(self) -> None:
        def strict(items):
            for o in (1, -1):
                counts = ccr.Counter(items)
                mags = {abs(v) for v in items if v}
                if all(counts[o * m] > counts[-o * m] for m in mags):
                    return True
            return False
        self.assertTrue(disagreements(strict, all_lists(5)))

    def test_mutant_one_orientation_only_caught(self) -> None:
        self.assertTrue(disagreements(lambda x: ccr.dominated(x, 1), all_lists(5)))

    def test_mutant_both_orientations_required_caught(self) -> None:
        both = lambda x: ccr.dominated(x, 1) and ccr.dominated(x, -1)
        self.assertTrue(disagreements(both, all_lists(5)))

    def test_mutant_verifier_without_residual_test_caught(self) -> None:
        def no_residual_test(items, pairs, residual):
            flat = [v for p in pairs for v in p] + list(residual)
            return all(y == -x and x != 0 for x, y in pairs) and \
                ccr.Counter(flat) == ccr.Counter(items)
        bad = disagreements(ccr.criterion, all_lists(4),
                            brute=lambda x: ccr.brute_force(x, no_residual_test))
        self.assertTrue(bad)

    def test_row_census_smallest_refusal(self) -> None:
        rc = ccr.row_census()
        self.assertEqual(rc["smallest_refusal"]["n"], 3)
        self.assertEqual(rc["smallest_refusal"]["terms"], [2, -1, -1])
        self.assertEqual(rc["short_row_disagreements"], 0)

    def test_row_census_counts(self) -> None:
        rc = ccr.row_census()
        self.assertEqual(rc["families"], 150)
        self.assertEqual(rc["families_two_or_more_magnitudes"], 54)
        self.assertEqual(rc["refusals"], 29)
        self.assertEqual(rc["refusing_rows_decided_by_search"], 29)
        self.assertEqual(rc["short_row_disagreements"], 0)

    def test_main_returns_zero(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = ccr.main()
        self.assertEqual(code, 0)
        self.assertTrue(buf.getvalue().rstrip().endswith("PASS"))


if __name__ == "__main__":
    unittest.main()
