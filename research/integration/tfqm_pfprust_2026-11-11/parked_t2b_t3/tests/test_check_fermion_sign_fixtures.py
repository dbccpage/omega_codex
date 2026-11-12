"""Tests for scripts/check_fermion_sign_fixtures.py (free triangle, Hubbard-Stratonovich
determinants, meron clusters, CAR response inertia). FINITE_COMPUTATION."""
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
SCRIPT = ROOT / "scripts/check_fermion_sign_fixtures.py"

spec = importlib.util.spec_from_file_location("check_fermion_sign_fixtures", SCRIPT)
fs = importlib.util.module_from_spec(spec)
sys.modules["check_fermion_sign_fixtures"] = fs
spec.loader.exec_module(fs)

RESULTS = {r["case"]: r for r in fs.run_cases()}


class FermionSignFixturesTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    def test_triangle_values(self):
        self.assertEqual(fs.triangle_hamiltonian(), [[0, -1, 1], [-1, 0, -1], [1, -1, 0]])
        r = fs.triangle_fixture()
        self.assertEqual(r["spectrum"], [-1, -1, 2])
        self.assertEqual(r["one_body_spectrum"], [-2, 1, 1])
        self.assertEqual(Fraction(r["euler_trace"]), Fraction(249, 27))

    def test_hubbard_witness_signs(self):
        du, dd, w, _ = fs.field_weight(4, fs.RING, 4, 2, 8, 2, False, 15721)
        self.assertTrue(du > 0 > dd and w < 0)
        du, dd, w, _ = fs.field_weight(3, fs.TRI_EDGES, 4, 2, 8, 1, False, 1281)
        self.assertTrue(du > 0 > dd and w < 0)

    def test_gauss_and_leibniz_agree(self):
        mu, md = fs.spin_products(3, fs.TRI_EDGES, 2, Fraction(3, 2), 2, 1, False, 37)
        for m in (mu, md):
            self.assertEqual(fs.det_gauss(m), fs.det_leibniz(m))

    def test_bond_order_matters(self):
        # the witness numbers depend on the sorted bond schedule; an unsorted kinetic
        # product gives a different matrix on the ring
        r = Fraction(2)
        c, s = (r + 1 / r) / 2, (r - 1 / r) / 2
        K = fs.eye(4)
        bl = list(fs.RING)
        for x, y in bl + bl[::-1]:
            B = fs.eye(4)
            B[x][x] = B[y][y] = c
            B[x][y] = B[y][x] = s
            K = fs.mul(B, K)
        self.assertNotEqual(K, fs.kinetic(4, fs.RING, 2))

    def test_meron_transfer_trace(self):
        self.assertEqual(fs.meron_transfer_trace(4, 2, 3), 912)

    def test_inertia_rows(self):
        rows = fs.car_fixture((1, 2))
        self.assertEqual(rows[1]["inertia"], [4, 1, 3])
        self.assertEqual(rows[2]["inertia"], [8, 1, 7])

    def test_sylvester_pair_step(self):
        P, D = fs.congruence([[0, 1, 0], [1, 0, 0], [0, 0, 0]])
        self.assertEqual(fs.verify_inertia([[0, 1, 0], [1, 0, 0], [0, 0, 0]], P, D), (1, 1, 1))

    def test_script_exit_and_summary(self):
        t = time.monotonic()
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("21/21 cases ok (5 valid accepted, 16 adversarial refused)", p.stdout)
        self.assertLess(time.monotonic() - t, 30)

    def test_script_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True,
                           text=True, encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0)
        rep = json.loads(p.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(len(rep["cases"]), 21)

    def test_source_text_has_no_floats_or_bare_asserts(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", src)
        self.assertNotIn("\n    assert ", src)


def _add(name):
    def t(self):
        self.case_ok(name)
    setattr(FermionSignFixturesTests, "test_" + name.replace(":", "_"), t)


for _name in RESULTS:
    _add(_name)

if __name__ == "__main__":
    unittest.main()
