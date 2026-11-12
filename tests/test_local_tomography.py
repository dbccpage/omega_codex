"""Tests for scripts/check_local_tomography.py (local tomography counts, product span
census, the real Y (x) Y witness, fiducial frames, gate calibration countermodels, the
Bell witness and the Tiles PPT certificate). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_local_tomography.py"

spec = importlib.util.spec_from_file_location("check_local_tomography", SCRIPT)
lt = importlib.util.module_from_spec(spec)
sys.modules["check_local_tomography"] = lt
spec.loader.exec_module(lt)

RESULTS = {r["case"]: r for r in lt.run_cases()}


class LocalTomographyTests(unittest.TestCase):
    def test_every_case_ok(self):
        for name, r in RESULTS.items():
            with self.subTest(case=name):
                self.assertTrue(r["ok"], r["detail"])

    def test_case_counts(self):
        self.assertEqual(sum(r["expect"] == "accept" for r in RESULTS.values()), 9)
        self.assertGreaterEqual(sum(r["expect"] == "refuse" for r in RESULTS.values()), 2)

    def test_dimension_identity_and_selection(self):
        for d in (1, 2, 4):
            self.assertEqual(lt.K(d, 4) == lt.K(d, 2) ** 2, d == 2)
        self.assertEqual((lt.K(1, 4), lt.K(4, 4), lt.K(2, 4)), (10, 28, 16))
        self.assertEqual(lt.K(0, 6), 6)  # d = 0 is the second unrestricted solution

    def test_real_qutrit_deficit(self):
        self.assertNotEqual(lt.K(1, 9), lt.K(1, 3) ** 2)
        self.assertEqual(lt.K(1, 9) - lt.K(1, 3) ** 2, 9)

    def test_hidden_coordinates_not_tautological(self):
        loc = lt.fiducials(2)
        zero = [[lt.G() for _ in range(4)] for _ in range(4)]
        rho = lt.kron(loc[0], loc[0])
        first, second = (rho, zero), (zero, rho)
        self.assertEqual(lt.doubled_product_test(loc[2], loc[3], first),
                         lt.doubled_product_test(loc[2], loc[3], second))
        self.assertNotEqual(lt.doubled_first_summand(first), lt.doubled_first_summand(second))
        # a broken first-summand test that also sums the summands no longer separates
        self.assertEqual(lt.trace(lt.madd(*first)), lt.trace(lt.madd(*second)))

    def test_checks_survive_optimize_flag(self):
        code = ("import importlib.util as u;s=u.spec_from_file_location('lt',%r);"
                "lt=u.module_from_spec(s);s.loader.exec_module(lt);"
                "lt.ptA=lambda a,n,m:a;r=lt.run_cases();"
                "print(sorted(x['case'] for x in r if not x['ok']))") % str(SCRIPT)
        out = subprocess.run([sys.executable, "-O", "-B", "-c", code], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn("valid:gates", out.stdout)

    def test_span_tuples(self):
        for d, t in lt.SPAN_EXPECT.items():
            self.assertEqual(lt.span_report(d), t)

    def test_witness_values_recomputed(self):
        detail = RESULTS["valid:witness"]["detail"]
        self.assertEqual(detail["F_on_bell"], "-1/2")
        self.assertEqual(detail["F_on_mixture"], "0")

    def test_gate_values(self):
        detail = RESULTS["valid:gates"]["detail"]
        self.assertEqual(detail, {"plus_i_ordinary": "0", "plus_i_twisted": "1/2",
                                  "plus_ordinary": "1/2", "plus_dephased": "1/4"})

    def test_real_witness_rank(self):
        detail = RESULTS["valid:real_witness"]["detail"]
        self.assertEqual((detail["product_span_rank"], detail["complement_dimension"]), (9, 1))

    def test_every_delta_entry_mutation_refused(self):
        base = lt.rkron(lt.rmat(lt.Y2), lt.rmat(lt.Y2))
        for i in range(4):
            for j in range(4):
                bad = [list(r) for r in base]
                bad[i][j] += 1
                with self.assertRaises(lt.Refusal):
                    lt.verify_real_witness(bad)

    def test_tiles_without_stopper_extendible(self):
        with self.assertRaises(lt.Refusal):
            lt.verify_upb(lt.TILES[:4])
        vecs, covers = lt.verify_upb(lt.TILES)
        self.assertEqual((len(vecs), covers), (5, 32))

    def test_rational_inputs_accepted_floats_refused(self):
        lt.gmat([[Fraction(1, 2), 0], [0, 1]])
        with self.assertRaises(lt.Refusal):
            lt.gmat([[0.5, 0], [0, 1]])

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(out.returncode, 0, out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")


if __name__ == "__main__":
    unittest.main()
