"""Tests for scripts/check_fusion_pentagon.py (fusion-ring laws, Frobenius-Perron
dimensions, pinned anyon data with the pentagon and both hexagons over cyclotomic fields,
the perturbation census, a Verlinde control and the level-2 Turaev-Viro pentagon).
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
SCRIPT = ROOT / "scripts/check_fusion_pentagon.py"

spec = importlib.util.spec_from_file_location("check_fusion_pentagon", SCRIPT)
fp = importlib.util.module_from_spec(spec)
sys.modules["check_fusion_pentagon"] = fp
spec.loader.exec_module(fp)

RESULTS = {r["case"]: r for r in fp.run_cases()}


class FusionPentagonCheckTests(unittest.TestCase):
    def test_every_case_ok(self):
        bad = [r for r in RESULTS.values() if not r["ok"]]
        self.assertEqual(bad, [])
        self.assertGreaterEqual(sum(r["expect"] == "refuse" for r in RESULTS.values()), 10)
        for name in ("ring_laws", "fp_dimensions", "model:ising", "model:fibonacci",
                     "census", "tv_level2"):
            self.assertIn(name, RESULTS)

    def test_reused_cyclotomic_carrier(self):
        # Q(zeta_n) comes from check_odd_prime_mubs.py; the inverse is added here.
        self.assertIs(fp.Cyc, fp._mubs.Cyc)
        K = fp.Cyc(16)
        sqrt2 = K.add(K.zeta(2), K.zeta(14))
        self.assertEqual(K.mul(sqrt2, sqrt2), K.of(2))
        self.assertEqual(K.mul(sqrt2, fp.k_inv(K, sqrt2)), K.of(1))
        with self.assertRaises(fp.Refusal):
            fp.k_inv(K, K.zero())

    def test_first_defects_of_the_ising_mutants(self):
        m = fp.ising_mutants()
        self.assertEqual(fp.first_defect(m["unit"]), ("unit", 1))
        self.assertEqual(fp.first_defect(m["lopsided"]), ("commutativity", 1, 2))
        self.assertEqual(fp.first_defect(m["psi_absorbs"]), ("associativity", (1, 1, 2), 0, 1, 0))
        self.assertIsNone(fp.first_defect(fp.ising_table()))

    def test_sigma_paths_and_fock_sectors(self):
        T = fp.ising_table()
        self.assertEqual(fp.path_counts(T, [1] * 10), [16, 0, 16])
        self.assertEqual(fp.fock_parity_sizes(5), (16, 16))
        with self.assertRaises(fp.Refusal):
            fp.path_counts(T, [1, 7])

    def test_characteristic_polynomials_and_global_dimension(self):
        self.assertEqual(fp.charpoly(fp.fusion_matrix(fp.su2_table(4), 1)), [0, 3, 0, -4, 0, 1])
        self.assertEqual(fp.charpoly(fp.global_matrix(fp.fibonacci_table())), [5, -5, 1])
        p = fp.charpoly(fp.global_matrix(fp.rep_s3_table()))
        self.assertTrue(fp.verify_largest_root(p, fp._q(6), fp.largest_root_interval(p)))

    def test_forged_fp_certificates_refused(self):
        p = fp.charpoly(fp.fusion_matrix(fp.fibonacci_table(), 1))
        lo, hi = fp.largest_root_interval(p)
        good = fp._q(Fraction(1, 2), Fraction(1, 2), 5)
        self.assertTrue(fp.verify_largest_root(p, good, (lo, hi)))
        with self.assertRaises(fp.Refusal):
            fp.verify_largest_root(p, fp._q(Fraction(1, 2), Fraction(-1, 2), 5), (lo, hi))
        with self.assertRaises(fp.Refusal):
            # an interval that misses the root
            fp.verify_largest_root(p, good, (Fraction(2), Fraction(3)))
        with self.assertRaises(fp.Refusal):
            fp.verify_largest_root(p, {"kind": "cubic", "minpoly": [-1, 0, 0, 1]}, (lo, hi))

    def test_z2_pentagon_reduces_to_omega_squared(self):
        # The Lean statement z2_pentagon_iff_q, sampled in Q(i): omega = +-1 pass, others fail
        # at the single tuple (1,1,1,1,0,0,1,1,0) with right side omega^2.
        K = fp.Cyc(4)
        T = fp.pointed_table([2])[0]
        for w, ok in ((1, True), (-1, True), (2, False), (3, False), (Fraction(1, 2), False)):
            cat = fp.Category(K, T, lambda lab, e, f, w=w: K.of(w) if lab == (1, 1, 1, 1) else K.of(1))
            d = fp.pentagon_defects(cat)
            self.assertEqual(d == [], ok, w)
            self.assertEqual(fp.verify_pentagon_claim(cat, d), d)
            if not ok:
                self.assertEqual(d, [(1, 1, 1, 1, 0, 0, 1, 1, 0)])
        # omega = 0: the block F^{111}_1 is singular, and the pentagon still fails.
        cat = fp.Category(K, T, lambda lab, e, f: K.zero() if lab == (1, 1, 1, 1) else K.of(1))
        self.assertEqual(cat.singular, [(1, 1, 1, 1)])
        self.assertEqual(fp.pentagon_defects(cat), [(1, 1, 1, 1, 0, 0, 1, 1, 0)])

    def test_census_lists(self):
        rep = fp.census()
        self.assertEqual(rep["fibonacci_F11"], fp.FIB_F11)
        self.assertEqual(rep["fibonacci_F01"], fp.FIB_F01)
        self.assertEqual(sorted(rep["fibonacci_R_1"]["mirror"]), fp.FIB_HEX)
        self.assertEqual(sorted(rep["three_fermion_R_12"]["direct"]), fp.TORIC_DIRECT)
        self.assertEqual(sorted(rep["three_fermion_R_12"]["mirror"]), fp.TORIC_MIRROR)
        self.assertEqual(rep["ising_F22"]["defects"], fp.ISING_F22)
        self.assertEqual(rep["ising_R_sigma_psi"]["direct"], [])

    def test_builder_and_checker_disagree_on_a_forged_list(self):
        fib, _, fd = fp.fibonacci_model()
        cat = fp.with_f(fib, (1, 1, 1, 1), 0, 1, fib.K.of(2))
        d = fp.pentagon_defects(cat)
        with self.assertRaises(fp.Refusal):
            fp.verify_pentagon_claim(cat, d[:-1] + [(0, 0, 0, 0, 0, 0, 0, 0, 0)])

    def test_independent_hexagon_beyond_rank_four(self):
        ms = fp.models()
        for name in ("double_z3", "z5_k2"):
            cat = ms[name][0]
            self.assertGreater(cat.r, 4)
            for form in ("direct", "mirror"):
                self.assertEqual(fp.hexagon_defects_independent(cat, form), [])
        # a perturbed rank-5 braiding is caught by both scans alike
        z5 = ms["z5_k1"][0]
        bad = fp._with_r(z5, (1, 1, 2), z5.K.of(1))
        d = fp.hexagon_defects(bad, "direct")
        self.assertNotEqual(d, [])
        self.assertEqual(fp.verify_hexagon_claim(bad, "direct", d), sorted(d))
        with self.assertRaises(fp.Refusal):
            fp.verify_hexagon_claim(bad, "direct", d[1:])

    def test_mirror_form_tamper_refused(self):
        self.assertTrue(RESULTS["refusal:mirror_form_tamper"]["ok"])
        ising, _, idata = fp.ising_model()
        cat = fp._with_r(ising, (1, 2, 1), idata["z"](4))
        self.assertEqual(fp.verify_hexagon_claim(cat, "mirror", fp.ISING_R121_MIRROR), fp.ISING_R121_MIRROR)

    def test_tv_table(self):
        F = fp.tv_table()
        self.assertEqual(F[(1, 1, 1, 1, 0, 0)], fp.s2(0, Fraction(-1, 2)))
        self.assertEqual(F[(1, 1, 1, 1, 2, 2)], fp.s2(0, Fraction(1, 2)))
        self.assertEqual(len(fp.tv_catalog_differences(F)), 6)
        with self.assertRaises(fp.Refusal):
            fp.ising_f(0, 0, 0, 0, 0, True)

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=600)
        self.assertEqual(out.returncode, 0, out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])


if __name__ == "__main__":
    unittest.main()
