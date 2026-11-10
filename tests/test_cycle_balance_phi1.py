"""Tests for scripts/check_cycle_balance_phi1.py (integer cycle balance by Smith normal
form, and Phi1 by active-set enumeration with a zero-gap dual). FINITE_COMPUTATION."""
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
SCRIPT = ROOT / "scripts/check_cycle_balance_phi1.py"

spec = importlib.util.spec_from_file_location("cycle_balance_phi1", SCRIPT)
cb = importlib.util.module_from_spec(spec)
sys.modules["cycle_balance_phi1"] = cb
spec.loader.exec_module(cb)

RESULTS = {r["case"]: r for r in cb.run_cases()}


class CycleBalancePhi1Tests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    # -- additional direct assertions
    def test_k0_values(self):
        r = cb.cycle_balance(cb.K0_D1, cb.K0_D2, cb.K0_Z)
        self.assertEqual((r["verdict"], r["kind"], r["modulus"]), ("OBSTRUCTED", "free", 0))
        cb.verify_cocycle_witness(cb.K0_D2, cb.K0_Z, r["row"], 0)
        b = cb.cycle_balance(cb.K0_D1, cb.K0_D2_WITH_F1, cb.K0_Z)
        self.assertEqual(b["preimage"], [0, 1])

    def test_phi1_values(self):
        for tid, vs, es, consistent in cb.GRAPHS:
            d0, w = cb.graph_rows(vs, es)
            r = cb.phi1(d0, w)
            self.assertEqual(r["status"], "CERTIFIED")
            self.assertEqual(r["value"], Fraction(0 if consistent else 1), tid)

    def test_phi1_uncertified_is_not_optimum(self):
        # a value with no dual is never returned as CERTIFIED: here no active set gives a dual
        # when the box check fails, so force it by monkeypatching verify_dual
        d0, w = cb.graph_rows(cb.GRAPHS[2][1], cb.GRAPHS[2][2])
        orig = cb.verify_dual
        try:
            def always_refuse(*a, **k):
                raise cb.Refusal("no dual")
            cb.verify_dual = always_refuse
            r = cb.phi1(d0, w)
        finally:
            cb.verify_dual = orig
        self.assertEqual(r["status"], "UNCERTIFIED")
        self.assertIsNone(r["y"])

    def test_rational_data(self):
        r = cb.phi1([[1], [1]], [Fraction(1, 2), Fraction(3, 2)])
        self.assertEqual(r["value"], Fraction(1))
        self.assertEqual(r["status"], "CERTIFIED")

    # -- script as a whole
    def test_script_exit_and_summary(self):
        t = time.monotonic()
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("35/35 cases ok (15 valid accepted, 20 adversarial refused)", p.stdout)
        self.assertLess(time.monotonic() - t, 20)

    def test_script_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0)
        rep = json.loads(p.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(len(rep["cases"]), 35)

    def test_source_text_has_no_floats(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", src)


def _add(name):
    def t(self):
        self.case_ok(name)
    setattr(CycleBalancePhi1Tests, "test_" + name.replace(":", "_"), t)


for _name in RESULTS:
    _add(_name)

if __name__ == "__main__":
    unittest.main()
