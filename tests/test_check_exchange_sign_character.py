"""Tests for scripts/check_exchange_sign_character.py. FINITE_COMPUTATION on the declared carriers."""
from __future__ import annotations

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_exchange_sign_character.py"
spec = importlib.util.spec_from_file_location("check_exchange_sign_character", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


class ExchangeSignCharacterCheckTests(unittest.TestCase):
    def test_run_passes(self):
        res = m.run_checks()
        self.assertTrue(res["ok"], res["mismatches"])
        self.assertEqual(res["label"], "FINITE_COMPUTATION")

    def test_counts(self):
        res = m.run_checks()
        self.assertEqual((res["maps"], res["characters"], res["nontrivial_characters"]), (4, 2, 1))
        self.assertEqual((res["relative_labels"], res["relative_labels_after_basepoint"]), (2, 1))
        self.assertEqual(res["free_involutions_on_three"], 0)

    def test_main_prints_pass(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertTrue(buf.getvalue().rstrip().endswith("PASS"))

    def test_trivial_group_law_is_refused(self):
        # every product is e: then the sign is no longer multiplicative
        with mock.patch.object(m, "c2_mul", lambda g, h: "e"):
            self.assertFalse(m.run_checks()["ok"])

    def test_label_rule_without_negation_is_refused(self):
        rule = lambda lab: all(lab[not x] == lab[x] for x in (False, True))
        with mock.patch.object(m, "is_relative_label", rule):
            self.assertFalse(m.run_checks()["ok"])

    def test_displacement_ignoring_basepoint_is_refused(self):
        with mock.patch.object(m, "displacement", lambda b, x: "r" if x else "e"):
            self.assertFalse(m.run_checks()["ok"])

    def test_inverted_displacement_is_refused(self):
        with mock.patch.object(m, "displacement", lambda b, x: "r" if b == x else "e"):
            self.assertFalse(m.run_checks()["ok"])

    def test_wrong_polarity_product_is_refused(self):
        # (-1)(-1) = -1: the sign stops being a character
        with mock.patch.object(m, "pol_mul", lambda a, b: -1 if -1 in (a, b) else 1):
            self.assertFalse(m.run_checks()["ok"])

    def test_three_polarities_are_refused(self):
        with mock.patch.object(m, "POL", (1, -1, 0)):
            self.assertFalse(m.run_checks()["ok"])


if __name__ == "__main__":
    unittest.main()
