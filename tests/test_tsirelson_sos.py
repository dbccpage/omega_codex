"""Tests for scripts/check_tsirelson_sos.py (the Tsirelson operator sum-of-squares
instances, the norm-admission controls, the deficit polynomial and the conductor of
sqrt 2). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_tsirelson_sos.py"

spec = importlib.util.spec_from_file_location("tsirelson_sos", SCRIPT)
ts = importlib.util.module_from_spec(spec)
sys.modules["tsirelson_sos"] = ts
spec.loader.exec_module(ts)

RESULTS = {r["case"]: r for r in ts.run_cases()}


class TsirelsonSOSTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    def test_every_case_passes(self):
        for name in RESULTS:
            with self.subTest(case=name):
                self.case_ok(name)
        self.assertEqual(sum(r["expect"] == "accept" for r in RESULTS.values()), 7)
        self.assertEqual(sum(r["expect"] == "refuse" for r in RESULTS.values()), 10)

    def test_rational_instance_values(self):
        r = ts.rational_instance()
        self.assertEqual(r["chsh"], Fraction(14, 5))
        self.assertEqual(r["chsh_sq"], Fraction(196, 25))
        self.assertEqual(r["variance_slack"] + r["operator_slack"], Fraction(4, 25))
        self.assertEqual(r["variance_slack"], 0)
        self.assertEqual(r["operator_slack"], Fraction(4, 25))
        self.assertLess(r["chsh"] * r["chsh"], 8)
        self.assertGreater(r["chsh"], 2)

    def test_zeta8_value_is_two_sqrt_two(self):
        a0, a1, b0, b1 = ts.zeta8_instance()
        B, _ = ts.certify_operator_model([a0, a1], [b0, b1], ts.Z8)
        phi = [ts.Z8(1), ts.Z8(0), ts.Z8(0), ts.Z8(1)]
        value = sum((u.conj() * v for u, v in zip(phi, ts.mat_vec(B, phi))), ts.Z8(0))
        # <phi|B|phi> / <phi|phi> = 2 s2, with <phi|phi> = 2
        self.assertEqual(value, ts.Z8(4) * ts.S2)
        self.assertEqual(ts.S2 * ts.S2, ts.Z8(2))

    def test_sos_certificate_on_pauli_settings(self):
        # the integer Pauli settings reach S^2 eigenvalue 8, and the certificate still holds
        z, x, i2 = (ts._q(m, ts.QI) for m in (ts.Z2, ts.X2, ts.I2))
        S, S2m = ts.certify_operator_model([ts.kron(z, i2), ts.kron(x, i2)],
                                           [ts.kron(i2, z), ts.kron(i2, x)], ts.QI)
        v = [ts.QI(1), ts.QI(0), ts.QI(0), ts.QI(-1)]
        self.assertEqual(ts.mat_vec(S2m, v), [ts.QI(8) * c for c in v])

    def test_conductor_certificates(self):
        for n in range(1, ts.N_MAX + 1):
            cert = ts.sqrt2_certificate(n)
            self.assertTrue(ts.verify_sqrt2_certificate(n, cert))
            self.assertEqual(cert[0] == "member", n % 8 == 0, n)
        with self.assertRaises(ts.Refusal):
            ts.verify_sqrt2_certificate(4, ("member", [0, 1, 0, -1]))
        with self.assertRaises(ts.Refusal):
            ts.verify_sqrt2_certificate(3, ("nonmember", 11))   # 2 is not a square mod 11, but 11 != 1 mod 3

    def test_cyclotomic_polynomials(self):
        self.assertEqual(ts.cyclotomic(8), [1, 0, 0, 0, 1])
        self.assertEqual(ts.cyclotomic(12), [1, 0, -1, 0, 1])
        self.assertEqual(ts.cyclotomic(1), [-1, 1])

    def test_inexact_inputs_refused(self):
        for bad in (0.5, True, "1/2"):
            with self.assertRaises(ts.Refusal):
                ts.QI(bad)
            with self.assertRaises(ts.Refusal):
                ts.QS2(bad)
        with self.assertRaises(ts.Refusal):
            ts.require_squared_chsh_bound(3)

    def test_cli_json(self):
        out = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True,
                             text=True, encoding="utf-8", check=True)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")


if __name__ == "__main__":
    unittest.main()
