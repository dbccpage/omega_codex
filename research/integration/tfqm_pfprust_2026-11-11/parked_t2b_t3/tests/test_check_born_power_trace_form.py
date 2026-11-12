"""Tests for scripts/check_born_power_trace_form.py (effect-additive trace form on rational
and Gaussian-rational matrices, the Z[zeta_12] readout cone, the power table).
FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import time
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_born_power_trace_form.py"

spec = importlib.util.spec_from_file_location("born_power_trace_form_check", SCRIPT)
bp = importlib.util.module_from_spec(spec)
sys.modules["born_power_trace_form_check"] = bp
spec.loader.exec_module(bp)

RESULTS = {r["case"]: r for r in bp.run_cases()}
F = Fraction


class BornPowerTraceFormCheckTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    # -- direct assertions
    def test_psd_certificate_reconstructs(self):
        c = bp.psd_certificate([[2, 1], [1, 1]])
        self.assertTrue(c["psd"])
        S = [[sum(d * w[i] * w[j] for d, w in c["terms"]) for j in range(2)] for i in range(2)]
        self.assertEqual(S, [[2, 1], [1, 1]])

    def test_psd_witness_is_negative(self):
        c = bp.psd_certificate([[1, 2], [2, 1]])
        self.assertFalse(c["psd"])
        self.assertLess(bp.qform(bp.matrix([[1, 2], [2, 1]]), c["witness"]), 0)
        c0 = bp.psd_certificate([[0, 1], [1, 0]])
        self.assertFalse(c0["psd"])
        self.assertLess(c0["value"], 0)

    def test_born_bound_independent(self):
        v = bp.born_valuation(bp.RHO3)
        A = bp.unit_sym(3, 0, 2)
        self.assertEqual({bp.extend(v, A, t) for t in (F(2), F(5), F(11, 3))}, {F(0)})
        self.assertEqual(bp.extend(v, bp.unit_sym(3, 1, 2), F(3)), F(-1, 5))

    def test_non_psd_rho_is_detected(self):
        bad = [[F(3, 2), F(1)], [F(1), F(-1, 2)]]
        c = bp.born_certificate(bp.born_valuation(bad), 2, [])
        self.assertEqual(c["rho"], bad)
        self.assertFalse(c["psd"])

    def test_power_rule_weights(self):
        w = bp.power_rule([[F(3, 5), F(4, 5)], [F(-4, 5), F(3, 5)]], [1, 0], 2)
        self.assertEqual(w, [F(9, 25), F(16, 25)])
        w1 = bp.power_rule([[F(3, 5), F(4, 5)], [F(-4, 5), F(3, 5)]], [1, 0], 1)
        self.assertEqual(w1, [F(3, 7), F(4, 7)])

    def test_zeta12_values(self):
        r = bp.zeta12_report()
        self.assertEqual(r["operator_rank"], 8)
        self.assertEqual(r["R11"], (11, 3))
        self.assertTrue(r["positive_definite_iff"])

    def test_gaussian_refuses_float(self):
        with self.assertRaises(bp.Refusal):
            bp.G(0.5, 0)

    # -- script as a whole
    def test_script_exit_and_summary(self):
        t = time.monotonic()
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("21/21 cases ok (10 valid accepted, 11 adversarial refused)", p.stdout)
        self.assertLess(time.monotonic() - t, 20)

    def test_script_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0)
        rep = json.loads(p.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(len(rep["cases"]), 21)

    def test_source_text_has_no_floats(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", src)


def _add(name):
    def t(self):
        self.case_ok(name)
    setattr(BornPowerTraceFormCheckTests, "test_" + name.replace(":", "_"), t)


for _name in RESULTS:
    _add(_name)

if __name__ == "__main__":
    unittest.main()
