"""Tests for scripts/check_odd_prime_mubs.py (odd-prime MUBs, Gauss and Weil sums, MUB
tomography inversion, the pseudo-density identity, the frame potential, square roots in
cyclotomic fields). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_odd_prime_mubs.py"

spec = importlib.util.spec_from_file_location("check_odd_prime_mubs", SCRIPT)
om = importlib.util.module_from_spec(spec)
sys.modules["check_odd_prime_mubs"] = om
spec.loader.exec_module(om)

RESULTS = {r["case"]: r for r in om.run_cases()}


class OddPrimeMubsCheckTests(unittest.TestCase):
    def test_every_case_ok(self):
        bad = [r for r in RESULTS.values() if not r["ok"]]
        self.assertEqual(bad, [])
        self.assertGreaterEqual(sum(r["expect"] == "refuse" for r in RESULTS.values()), 2)
        self.assertIn("lean_d3_table", RESULTS)

    def test_cyclotomic_polynomials(self):
        self.assertEqual(om.cyclotomic_poly(3), [1, 1, 1])
        self.assertEqual(om.cyclotomic_poly(4), [1, 0, 1])
        self.assertEqual(om.cyclotomic_poly(12), [1, 0, -1, 0, 1])
        self.assertEqual(len(om.cyclotomic_poly(7)) - 1, 6)

    def test_eisenstein_pairs_match_lean_carrier(self):
        # Q(zeta_3) coefficients (a, b) are the Eis pairs a + b omega of RelativePhaseWitness:
        # omega^2 = -1 - omega, conj(a + b omega) = (a - b) - b omega.
        K = om.Cyc(3)
        w = K.zeta(1)
        self.assertEqual(w, (0, 1))
        self.assertEqual(K.mul(w, w), (-1, -1))
        self.assertEqual(K.conj((5, 2)), (3, -2))
        self.assertEqual(om.gauss_sum(3, K), (1, 2))
        self.assertEqual(K.mul((1, 2), (1, 2)), (-3, 0))

    def test_reused_helpers(self):
        # enorm comes from check_relative_phase_witness.py, rank_exact from
        # check_cycle_balance_phi1.py; pin both so that a change there fails here.
        self.assertEqual(om.enorm((1, 2)), 3)
        self.assertEqual(om.enorm((2, -1)), 7)
        self.assertEqual(om.rank_exact([[1, 2], [2, 4]]), 1)
        self.assertEqual(om.rank_exact([[Fraction(1, 2), 0], [0, 1]]), 2)

    def test_weil_counts(self):
        r = om.verify_weil(om.GF(5, 1))
        self.assertEqual((r["linear_sums_checked"], r["gauss_sums_checked"]), (4, 20))
        r = om.verify_weil(om.GF(3, 2))
        self.assertEqual((r["q"], r["gauss_sums_checked"]), (9, 72))

    def test_gram_counts_and_d_plus_one(self):
        K, bases = om.chirp_bases_prime(5)
        self.assertEqual(len(bases), 6)
        self.assertEqual(om.verify_mub_gram(K, bases), 30 * 30)
        with self.assertRaises(om.Refusal):
            om.verify_mub_gram(K, bases[:5])

    def test_frame_potential_values(self):
        K, bases = om.chirp_bases_prime(3)
        self.assertEqual(om.frame_potential(K, sum(bases, [])), 24)
        self.assertEqual(om.frame_potential(K, sum(bases[:2], [])), 8)

    def test_pseudo_density_is_not_a_state(self):
        # tr rho = 1 and tr rho^2 = d for one choice, computed directly
        K, bases = om.chirp_bases_prime(3)
        rho = om.mat_scale(K, K.of(-1), om.ident(K, 3))
        for B in bases:
            rho = om.mat_add(K, rho, om.projector(K, B[0]))
        self.assertEqual(om.trace(K, rho), K.of(1))
        self.assertEqual(om.tr_prod(K, rho, rho), K.of(3))

    def test_reconstruction_returns_rho(self):
        K, bases = om.complete_set(2)
        rho = om.sample_states(K, 2)["cyclotomic_coherence"]
        self.assertEqual(om.reconstruct(K, bases, rho), rho)

    def test_sqrt_values(self):
        K = om.Cyc(8)
        r = om.sqrt_in_cyclotomic(2, 8)
        self.assertEqual(K.mul(r, r), K.of(2))
        r = om.sqrt_in_cyclotomic(-1, 4)
        self.assertEqual(r, om.Cyc(4).zeta(1))
        self.assertEqual(om.conductor(5), 5)
        self.assertEqual(om.conductor(3), 12)
        self.assertEqual(om.conductor(-3), 3)
        with self.assertRaises(om.Refusal):
            om.sqrt_in_cyclotomic(4, 8)

    def test_refusals_are_refusals(self):
        for name, r in RESULTS.items():
            if r["expect"] == "refuse":
                self.assertTrue(r["detail"].startswith("refused:"), name)

    def test_negative_controls_reach_the_identity(self):
        # with the input guards off, the identity itself fails
        self.assertIn("27 != 9", RESULTS["refusal:gf9_reducible_modulus_weil_identity_fails"]["detail"])
        for name in ("refusal:inversion_incomplete_family_a_ne_rho",
                     "refusal:inversion_not_trace_one_a_ne_rho"):
            self.assertIn("differs from rho", RESULTS[name]["detail"])
        # characteristic two is refused by the Weil checker, not by a separate guard
        with self.assertRaises(om.Refusal) as ctx:
            om.verify_weil(om.GF(2, 1))
        self.assertIn("!= 2", str(ctx.exception))
        self.assertIn("!= 2", RESULTS["refusal:characteristic_two"]["detail"])

    def test_main_exit_and_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")

    def test_slow_flag(self):
        names = {r["case"]: r for r in om.run_cases(slow=True)}
        for q in ("weil:q9", "weil:q25", "weil:q27", "chirp_mubs:q9"):
            self.assertTrue(names[q]["ok"], names[q]["detail"])


if __name__ == "__main__":
    unittest.main()
