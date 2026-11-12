"""Tests for scripts/check_modular_recoupling.py (modular data and central charges, indicators,
SU(2)_k and classical recoupling, the Ising braid image, finite-group and surface counts).
FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_modular_recoupling.py"

spec = importlib.util.spec_from_file_location("check_modular_recoupling", SCRIPT)
mr = importlib.util.module_from_spec(spec)
sys.modules["check_modular_recoupling"] = mr
spec.loader.exec_module(mr)

RESULTS = {r["case"]: r for r in mr.run_cases()}


class ModularRecouplingCheckTests(unittest.TestCase):
    def test_every_case_ok(self):
        bad = [r for r in RESULTS.values() if not r["ok"]]
        self.assertEqual(bad, [])
        self.assertGreaterEqual(sum(r["expect"] == "refuse" for r in RESULTS.values()), 15)
        for name in ("modular", "cyclic_pointed", "indicators", "su2_level", "classical_6j",
                     "ising_braid", "groups", "mednykh"):
            self.assertEqual(RESULTS[name]["expect"], "accept")

    def test_reused_carriers(self):
        self.assertIs(mr.Cyc, mr._fp.Cyc)
        self.assertIs(mr.Category, mr._fp.Category)
        self.assertIs(mr._mubs, mr._fp._mubs)

    def test_real_sign_certificates(self):
        K = mr.Cyc(5)
        g5 = mr._mubs.gauss_sum(5, K)
        self.assertEqual(mr.real_sign(K, g5), 1)
        self.assertEqual(mr.real_sign(K, K.scale(-1, g5)), -1)
        lo, hi = mr.pi_bounds(10)
        self.assertTrue(lo < Fraction(355, 113) and Fraction(333, 106) < lo < hi)
        with self.assertRaises(mr.Refusal):
            mr.real_sign(mr.Cyc(4), mr.Cyc(4).zeta(1))

    def test_central_charges(self):
        rbs = mr.ribbons()
        self.assertEqual(mr.central_charge_mod4(rbs["fibonacci"]), Fraction(14, 5))
        self.assertEqual(mr.central_charge_mod4(rbs["fibonacci_conj"]), Fraction(6, 5))
        two = rbs["ising"].K.of(2)
        self.assertEqual(mr.central_charge_mod8(rbs["ising"], two), Fraction(1, 2))
        self.assertEqual(mr.central_charge_mod8(rbs["ising_other"], two), Fraction(9, 2))
        self.assertEqual(mr.central_charge_mod8(rbs["ising_conj"], two), Fraction(15, 2))
        self.assertEqual(mr.central_charge_mod8(rbs["three_fermion"], rbs["three_fermion"].K.of(2)), 4)
        with self.assertRaises(mr.Refusal):
            mr.central_charge_mod8(rbs["ising"], rbs["ising"].K.of(-2))
        with self.assertRaises(mr.Refusal):
            mr.verify_central_claim(rbs["ising"], Fraction(9, 2), two)

    def test_ground_states_and_indicators(self):
        rbs = mr.ribbons()
        self.assertEqual([mr.ground_states(rbs["ising"], g) for g in range(4)], [1, 3, 10, 36])
        self.assertEqual(mr.bantay(rbs["semion"], 1), -1)
        self.assertEqual(mr.fs_from_f(rbs["semion_d_minus"], 1), 1)
        self.assertEqual(mr.bantay(rbs["ising_other"], 1), -1)

    def test_symmetric_braidings_are_degenerate(self):
        for exp in (0, 1):
            cat, dims, _ = mr._fp.pointed_model([2], [[exp]], 2)
            with self.assertRaises(mr.Refusal):
                mr.modular_defects(mr.ribbon_of(cat, dims, "sym"))

    def test_classical_6j_counts(self):
        self.assertEqual(len(mr.admissible6(6)), 3418)
        self.assertEqual(len(mr.symmetry_group()), 24)
        self.assertEqual(len(mr.ortho_tuples(6)), 1928)
        self.assertEqual(len(mr.be_tuples(3)), 1207)
        self.assertTrue(mr.be_holds(6, 6, 0, 6, 0, 6, 0, 6, 6, 6))

    def test_braid_closure_and_forgery(self):
        K, gens, _ = mr.ising_generators()
        el, w = mr.closure(K, gens, 1000)
        self.assertEqual(mr.verify_closure(K, gens, el, w), 192)
        with self.assertRaises(mr.Refusal):
            mr.verify_closure(K, gens, el[1:], w[1:])
        bad = list(w)
        bad[5] = bad[6]
        with self.assertRaises(mr.Refusal):
            mr.verify_closure(K, gens, el, bad)

    def test_group_counts(self):
        q = mr.q8()
        self.assertEqual(q.commuting_pairs(), 40)
        self.assertEqual(mr.commutator_distribution(q)[:2], [40, 24])
        self.assertEqual(mr.surface_counts(q, 2), [40, 2176])
        self.assertEqual(mr.brute_genus_two(mr.sym(3)), 486)
        self.assertEqual(mr.mednykh(mr.sl2(5), mr.DEGREES["SL(2,5)"], 2), 3309120)
        with self.assertRaises(mr.Refusal):
            mr.Group(mr.LATIN5)
        with self.assertRaises(mr.Refusal):
            mr.verify_degrees(mr.sym(3), [1, 1, 1, 1, 1, 1])

    def test_q8_table_matches_lean_encoding(self):
        q = mr.q8()
        # 2 = i, 4 = j, 6 = k, 1 = -1: i j = k, j i = -k, i i = -1.
        self.assertEqual((q.mul(2, 4), q.mul(4, 2), q.mul(2, 2)), (6, 7, 1))

    def test_cli_json(self):
        out = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True, text=True,
                             encoding="utf-8", timeout=600)
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertTrue(json.loads(out.stdout)["ok"])


if __name__ == "__main__":
    unittest.main()
