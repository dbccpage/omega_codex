"""Tests for scripts/check_chord_square_repair_census.py. FINITE_COMPUTATION, N in {2,3,4}."""
from __future__ import annotations

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_chord_square_repair_census.py"
spec = importlib.util.spec_from_file_location("check_chord_square_repair_census", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RES = m.run_checks()


class T(unittest.TestCase):
    def test_overall(self):
        self.assertTrue(RES["ok"], RES["mismatches"])
        self.assertEqual(RES["label"], "FINITE_COMPUTATION")

    def test_control(self):
        self.assertTrue(RES["control_ok"])
        t = [0]
        self.assertTrue(m.verify_repair((1, 0, 0, 0, 0), (0, 0, 0, 0, 0), 3, 1, t))

    def test_negative_outer_blind(self):
        t = [0]
        w = (0, 0, 0, 0, 1)
        self.assertTrue(m.wrong_outer_criterion(w, 3))
        self.assertFalse(m.has_section_search(w, 3, t))
        self.assertFalse(m.has_section_faces(w, 3))

    def test_negative_price_two_claim(self):
        t = [0]
        w = (1, 0, 1, 0, 0)
        self.assertEqual(m.price_rule(w, 3), 2)
        for i in range(5):
            for v in (1, 2):
                u = list(w)
                u[i] = (u[i] + v) % 3
                self.assertFalse(m.verify_repair(w, tuple(u), 3, 1, t))
        self.assertTrue(RES["negatives_refused"])

    def test_counts_match_expected(self):
        for k, v in m.EXPECTED.items():
            self.assertEqual(RES[k], v, k)

    def test_legacy_receipt_numbers(self):
        self.assertEqual([RES[f"n{n}_outer_blind_wrong"] for n in (2, 3, 4)], [8, 54, 192])
        self.assertEqual([RES[f"n{n}_classes"] for n in (2, 3, 4)], [4, 9, 16])
        self.assertEqual(RES["n4_price_class_counts"], [1, 9, 6])

    def test_main(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = m.main()
        out = buf.getvalue()
        self.assertEqual(rc, 0)
        self.assertIn("PASS", out)
        self.assertIn("FINITE_COMPUTATION", out)

    def test_mutation(self):
        for key in ("n3_sections", "n4_outer_blind_wrong", "n3_price_counts"):
            mut = dict(m.EXPECTED)
            mut[key] = mut[key] + 1 if isinstance(mut[key], int) else [mut[key][0] + 1] + mut[key][1:]
            r = m.run_checks(expected=mut)
            self.assertFalse(r["ok"])
            self.assertIn(key, [x["count"] for x in r["mismatches"]])


if __name__ == "__main__":
    unittest.main()
