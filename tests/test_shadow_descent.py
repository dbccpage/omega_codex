"""Tests for scripts/check_shadow_descent.py (population shadows of finite channels, the
measure-and-prepare lift, phase averaging, the decoherence functional and Gaussian
preimages of simplex points). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_shadow_descent.py"

spec = importlib.util.spec_from_file_location("shadow_descent", SCRIPT)
sd = importlib.util.module_from_spec(spec)
sys.modules["shadow_descent"] = sd
spec.loader.exec_module(sd)

RESULTS = {r["case"]: r for r in sd.run_cases()}

VALID = [
    "amplitude_damping_shadow", "composition_defect", "decoherence_functional",
    "measure_prepare_lift", "phase_average_dephasing", "shadow_depends_on_basis",
    "shadow_does_not_fix_channel", "shadow_is_choi_diagonal", "simplex_preimages",
    "stochastic_l1_contraction_box",
]
REFUSALS = [
    "refusal:float_entry", "refusal:forged_shadow", "refusal:leaky", "refusal:non_unit_phase",
    "refusal:not_probability", "refusal:signed_choi_lift", "refusal:signed_lift",
    "refusal:trivial_group_dephasing",
]


class ShadowDescentTests(unittest.TestCase):
    def test_every_case_present_and_ok(self):
        self.assertEqual(sorted(RESULTS), sorted(VALID + REFUSALS))
        for name, r in RESULTS.items():
            self.assertTrue(r["ok"], f"{name}: {r['detail']}")
        for name in REFUSALS:
            self.assertEqual(RESULTS[name]["expect"], "refuse")
            self.assertTrue(RESULTS[name]["detail"].startswith("refused:"))

    def test_shared_shadow_values(self):
        half = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
        self.assertEqual(sd.shadow(sd._hadamard()), half)
        self.assertEqual(sd.shadow(sd._depolarising()), half)
        self.assertEqual(sd.shadow(sd._h_then_dephase()), half)
        self.assertNotEqual(sd.apply(sd._hadamard(), sd.KET0), sd.apply(sd._depolarising(), sd.KET0))

    def test_composition_defect_value(self):
        r = sd.channel([(1, sd._rot())])
        k = sd.shadow(r)
        kt = [[k[j][i] for j in range(2)] for i in range(2)]
        self.assertEqual(sd.rmul(kt, k), [[F(337, 625), F(288, 625)], [F(288, 625), F(337, 625)]])

    def test_lift_values(self):
        K = [[F(9, 25), 0], [F(16, 25), 1]]
        self.assertEqual(sd.shadow(sd.lift(K)), K)
        with self.assertRaises(sd.Refusal):
            sd.lift([[F(1, 2), 0], [F(1, 2), 1]])  # 1/2 is not a rational square
        with self.assertRaises(sd.Refusal):
            sd.lift([[F(1, 4), 0], [F(1, 4), 1]])  # column sum 1/2

    def test_amplitude_damping_decay_probability(self):
        damp = sd.channel([(1, [[1, 0], [0, F(3, 5)]]), (1, [[0, F(4, 5)], [0, 0]])])
        self.assertEqual(sd.shadow(damp)[0][1], F(16, 25))

    def test_dephasing_refusals(self):
        sd.claim_dephases(sd.phase_group([(1, 0), (-1, 0)]), 3)
        with self.assertRaises(sd.Refusal):
            sd.claim_dephases(sd.phase_group([(1, 0)]), 2)
        with self.assertRaises(sd.Refusal):
            # unit entries whose sum is 2, not 0: the cross term survives
            sd.claim_dephases(sd.phase_group([(1, 0), (1, 0)]), 2)

    def test_preimages(self):
        self.assertFalse(sd.gaussian_preimage_exists([F(1, 4), F(3, 4)]))
        self.assertTrue(sd.gaussian_preimage_exists([F(1, 3), F(2, 3)]))
        self.assertFalse(sd.rational_preimage_exists([F(1, 3), F(2, 3)]))
        self.assertFalse(sd.rational_preimage_exists([F(1, 4), F(1, 4), F(1, 2)]))
        self.assertTrue(sd.rational_preimage_exists([F(1, 9), F(4, 9), F(4, 9)]))
        self.assertTrue(sd.rational_preimage_exists([F(1, 2), F(1, 2)]))

    def test_reused_gaussian_helpers(self):
        # gnorm, gadd, gmul, gconj come from scripts/check_relative_phase_witness.py; pin them on
        # Fraction pairs so a change there cannot silently change this check.
        self.assertEqual(sd.gmul((F(1, 2), F(0)), (F(0), F(1, 3))), (F(0), F(1, 6)))
        self.assertEqual(sd.gmul((F(1), F(2)), (F(3), F(-1, 2))), (F(4), F(11, 2)))
        self.assertEqual(sd.gadd((F(1, 2), F(1)), (F(1, 3), F(-1))), (F(5, 6), F(0)))
        self.assertEqual(sd.gconj((F(2, 3), F(5, 7))), (F(2, 3), F(-5, 7)))
        self.assertEqual(sd.gnorm((F(3, 5), F(4, 5))), F(1))
        self.assertIs(type(sd.gnorm((F(1, 2), F(1, 3)))), F)

    def test_psd_and_claims(self):
        self.assertTrue(sd.is_psd(sd.gm([[1, 1], [1, 1]])))
        self.assertFalse(sd.is_psd(sd.gm([[1, 2], [2, 1]])))
        self.assertFalse(sd.is_psd(sd.gm([[0, 1], [1, 0]])))
        self.assertFalse(sd.is_psd(sd.gm([[1, (0, 1)], [(0, 1), 1]])))  # not Hermitian
        self.assertTrue(sd.is_psd(sd.gm([[2, (0, 1)], [(0, -1), 1]])))
        self.assertTrue(sd.claim_shadow(sd._hadamard(), [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]))
        with self.assertRaises(sd.Refusal):
            sd.claim_shadow(sd._hadamard(), [[1, 0], [0, 1]])

    def test_float_refused(self):
        with self.assertRaises(sd.Refusal):
            sd.g(0.5)

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=600)
        self.assertEqual(out.returncode, 0, out.stderr)
        data = json.loads(out.stdout)
        self.assertEqual(data["label"], "FINITE_COMPUTATION")
        self.assertTrue(data["ok"])
        self.assertEqual(len(data["cases"]), len(VALID) + len(REFUSALS))


if __name__ == "__main__":
    unittest.main()
