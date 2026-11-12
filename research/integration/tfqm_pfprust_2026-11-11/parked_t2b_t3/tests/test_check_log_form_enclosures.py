"""Tests for scripts/check_log_form_enclosures.py (exact log forms of entropies, Sturm root
isolation, enclosures beyond DER-179, Neville interval countermodels). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_log_form_enclosures.py"

spec = importlib.util.spec_from_file_location("log_form_enclosures", SCRIPT)
lf = importlib.util.module_from_spec(spec)
sys.modules["log_form_enclosures"] = lf
spec.loader.exec_module(lf)

RESULTS = {r["case"]: r for r in lf.run_cases()}
F = Fraction


class LogFormEnclosuresTests(unittest.TestCase):
    def test_every_case_ok(self):
        bad = [r for r in RESULTS.values() if not r["ok"]]
        self.assertEqual(bad, [])
        self.assertGreaterEqual(sum(r["expect"] == "accept" for r in RESULTS.values()), 15)
        self.assertGreaterEqual(sum(r["expect"] == "refuse" for r in RESULTS.values()), 20)

    def test_entropy_form_and_value(self):
        form = lf.shannon([F(3, 4), F(1, 4)])
        self.assertEqual(form, {2: F(2), 3: F(-3, 4)})
        lo, hi = lf.enclosure(form, 64)
        # S(3/4, 1/4) = 0.5623351446188083...
        ref = F(5623351446188083, 10 ** 16)
        self.assertTrue(lo - F(1, 10 ** 15) <= ref <= hi + F(1, 10 ** 15))
        self.assertLessEqual(hi - lo, F(1, 2 ** 64))

    def test_equality_is_decided_without_enclosures(self):
        a = lf.joint_entropy([[1, 1], [2, 2]])
        b = lf.lf_add(lf.shannon([F(1, 3), F(2, 3)]), lf.shannon([F(1, 2), F(1, 2)]))
        self.assertEqual(lf.compare(a, b, 0), 0)
        self.assertTrue(lf.form_value_is_zero(lf.lf_sub(a, b)))
        self.assertFalse(lf.form_value_is_zero(lf.lf_sub(a, lf.shannon([F(1, 2), F(1, 2)]))))

    def test_refusals_are_typed(self):
        with self.assertRaises(lf.Refusal):
            lf.compare(lf.ln_rational(1001), lf.ln_rational(1000), 4)
        with self.assertRaises(lf.Refusal):
            lf.relative([F(1, 2), F(1, 2)], [1, 0])
        with self.assertRaises(lf.Refusal):
            lf.shannon([0.25, F(3, 4)])
        with self.assertRaises(lf.Refusal):
            lf.arccos(F(3, 2), 10)

    def test_forged_certificates_refused(self):
        cert = lf.spectral_entropy([[F(2, 3), F(1, 6)], [F(1, 6), F(1, 3)]], 12)
        lo, hi = lf.verify_spectral_entropy(cert)
        with self.assertRaises(lf.Refusal):
            lf.verify_spectral_entropy(dict(cert, entropy=(lo, hi - F(1, 2 ** 10))))
        roots = lf.isolate([0, -2, 0, 1])
        with self.assertRaises(lf.Refusal):
            lf.verify_isolation([0, -2, 0, 1], [r for r in roots if r[0] == "interval"])

    def test_neville_values(self):
        rec = lf.neville_interval([F(0), F(2), F(1)], [(F(-1), F(1))] * 3, F(3))
        self.assertEqual((rec.lo, rec.hi), (F(-13), F(13)))
        self.assertEqual(lf.lagrange_weights([F(0), F(2), F(1)], F(3)), [1, 3, -3])
        z = lf._nev.neville_at_zero((4, 6, 8), [912, 33012, 973824], 2)
        self.assertEqual(z.value, F(20241820, 7))

    def test_enclosure_widths(self):
        for f, x in ((lf.arctan, F(3)), (lf.sin_enc, F(7)), (lf.cos_enc, F(-9, 2)),
                     (lf.arccos, F(1, 5)), (lf.arccosh, F(5, 4))):
            lo, hi = f(x, 48)
            self.assertLessEqual(hi - lo, F(1, 2 ** 48))
            self.assertIs(type(lo), Fraction)

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")


if __name__ == "__main__":
    unittest.main()
