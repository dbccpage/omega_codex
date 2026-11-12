"""Tests for scripts/check_rational_gleason.py (rational frame functions that are not
quadratic: parity, the 2-adic exotic function, the 3-adic residual s3 on Z^3 and Q(i)^3,
nine-ray tomography, the rho2 positivity gap). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_rational_gleason.py"

spec = importlib.util.spec_from_file_location("check_rational_gleason", SCRIPT)
rg = importlib.util.module_from_spec(spec)
sys.modules["check_rational_gleason"] = rg
spec.loader.exec_module(rg)

RESULTS = {r["case"]: r for r in rg.run_cases()}


class RationalGleasonTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    def test_every_case(self):
        for name in RESULTS:
            with self.subTest(case=name):
                self.case_ok(name)

    def test_case_mix(self):
        kinds = [r["expect"] for r in RESULTS.values()]
        self.assertGreaterEqual(kinds.count("accept"), 8)
        self.assertGreaterEqual(kinds.count("break"), 2)
        self.assertGreaterEqual(kinds.count("refuse"), 2)

    def test_lean_fixtures(self):
        # The values stated in lean4/WitnessedDifference/RationalGleasonCountermodels.lean.
        self.assertEqual(rg.s3_real((1, 1, 1)), 1)
        self.assertEqual(rg.s3_real((1, 1, -2)), -1)
        self.assertEqual(rg.s3_real((1, -1, 0)), 0)
        self.assertEqual([rg.exotic3(v) for v in ((1, 1, 0), (1, -1, 1), (-1, 1, 2))], [0, 1, 2])
        defect = (rg.exotic3((1, 1, 1)) * 3 + sum(rg.exotic3(e) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
                  - 2 * sum(rg.exotic3(v) for v in ((1, 1, 0), (1, 0, 1), (0, 1, 1))))
        self.assertEqual(defect, 6)
        self.assertEqual(rg.form4(rg.RHO2_TIMES_4, (2, 1, 0, 0)), -2)

    def test_scaling_invariance(self):
        for v in rg.real_box(2):
            for m in (-9, -3, -1, 2, 3, 5):
                self.assertEqual(rg.s3_real(tuple(m * x for x in v)), rg.s3_real(v))
            for k in (-3, -1, 3, 5):
                if any(x % 2 for x in v):
                    self.assertEqual(rg.sgn(tuple(k * x for x in v)), rg.sgn(v))
        for u in rg.gauss_rays(1)[:40]:
            for lam in ((3, 0), (1, 1), (2, -3)):
                self.assertEqual(rg.s3_lead(tuple(rg.gmul(lam, z) for z in u)), rg.s3_lead(u))

    def test_cabello_table_is_the_lean_table(self):
        self.assertEqual(rg.match_lean_cabello(rg.CABELLO_BASES), 18)
        contexts, h020 = rg.lean_cabello_table()
        self.assertEqual(len(contexts), 9)
        self.assertEqual(len(h020), 18)
        forged = [list(b) for b in rg.CABELLO_BASES]
        forged[0] = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
        with self.assertRaises(rg.Refusal):
            rg.match_lean_cabello(forged)

    def test_zero_ray_refused(self):
        with self.assertRaises(rg.Refusal):
            rg.check_bases([((0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0))])

    def test_values_are_exact(self):
        self.assertIsInstance(rg.exotic_qi3(((1, 0), (1, 0), (1, 0))), Fraction)
        self.assertEqual(rg.exotic_qi3(((1, 0), (1, 0), (1, 0))), Fraction(2, 3))

    def test_script_exit_and_summary(self):
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", timeout=300)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("FINITE_COMPUTATION: PASS", p.stdout)

    def test_script_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True, text=True,
                           encoding="utf-8", timeout=300)
        self.assertEqual(p.returncode, 0, p.stderr)
        data = json.loads(p.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")

    def test_source_text_has_no_floats(self):
        text = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", text)
        self.assertNotIn("import math\n", text)


if __name__ == "__main__":
    unittest.main()
