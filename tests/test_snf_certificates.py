"""Tests for scripts/check_snf_certificates.py (Smith certificates with supplied inverses,
rank certificates over Q, integral homology, UCT, Bockstein, flat Z/n classes, observer
soundness). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import re
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_snf_certificates.py"
LEAN = ROOT / "lean4/WitnessedDifference/SmithCertificate.lean"
WDP2 = ROOT / "lean4/WitnessedDifference/WdpBatch2.lean"

spec = importlib.util.spec_from_file_location("snf_certificates", SCRIPT)
sc = importlib.util.module_from_spec(spec)
sys.modules["snf_certificates"] = sc
spec.loader.exec_module(sc)

RESULTS = {r["case"]: r for r in sc.run_cases()}


def lean_table(text, name):
    block = text.split(f"def {name} : List (List Int) :=")[1].split("/-")[0]
    return [[int(x) for x in row.split(",")] for row in re.findall(r"\[([-0-9, ]+)\]", block)]


class SnfCertificateTests(unittest.TestCase):
    def test_every_case(self):
        for name, r in RESULTS.items():
            with self.subTest(case=name):
                self.assertTrue(r["ok"], r["detail"])

    def test_counts_of_cases(self):
        self.assertGreaterEqual(sum(r["expect"] == "accept" for r in RESULTS.values()), 1)
        self.assertGreaterEqual(sum(r["expect"] == "refuse" for r in RESULTS.values()), 2)

    def test_lean_rp2_tables_pass_the_python_verifier(self):
        lean = LEAN.read_text(encoding="utf-8")
        A = lean_table(WDP2.read_text(encoding="utf-8"), "rp2Delta1Table")
        cert = {k: lean_table(lean, n) for k, n in
                (("U", "rp2U"), ("L", "rp2L"), ("V", "rp2V"), ("R", "rp2R"), ("D", "rp2D"))}
        ds = sc.verify_certificate(A, **cert)
        self.assertEqual(ds, [1] * 9 + [2])
        # the Lean loop013 is not in the image of d2 = (delta^1)^T; twice it is
        d2 = sc.cb_transpose(A)
        z = [0] * 15
        z[0], z[6], z[2] = 1, 1, -1
        c2 = sc.emit_certificate(d2)
        self.assertFalse(sc.image_membership(d2, c2, z)["member"])
        self.assertTrue(sc.image_membership(d2, c2, [2 * x for x in z])["member"])

    def test_lean_flat_counts_match_formula(self):
        cells = {"rp2": (1, [(0, 0)], [[(0, 2)]]), "klein": (1, [(0, 0), (0, 0)], [[(1, 2)]]),
                 "torus": (1, [(0, 0), (0, 0)], [[]]), "m3": (1, [(0, 0)], [[(0, 3)]]),
                 "m4": (1, [(0, 0)], [[(0, 4)]])}
        lean_values = {("rp2", 2): 2, ("rp2", 3): 1, ("rp2", 4): 2, ("klein", 2): 4, ("klein", 3): 3,
                       ("klein", 4): 8, ("torus", 3): 9, ("m3", 3): 3, ("m3", 2): 1, ("m4", 4): 4,
                       ("m4", 2): 2}
        for (name, n), v in lean_values.items():
            V, E, F = cells[name]
            self.assertEqual(sc.flat_count_formula(V, E, F, n), v, (name, n))
            self.assertEqual(sc.flat_count_brute(V, E, F, n), v, (name, n))

    def test_bockstein_values_match_lean(self):
        self.assertEqual(sc.bockstein([[[0]], [[2]]], 1, [1]), [1])
        self.assertEqual(sc.bockstein([[[0, 0]], [[0], [2]]], 1, [1, 0]), [0])
        self.assertEqual(sc.bockstein([[[0, 0]], [[0], [2]]], 1, [0, 1]), [1])
        self.assertEqual(sc.bockstein([[[0]], [[4]]], 1, [1]), [0])

    def test_rank_certificate_rational(self):
        M = [[Fraction(1, 2), Fraction(1)], [Fraction(1), Fraction(2)]]
        c = sc.emit_rank_certificate(M)
        self.assertEqual(sc.verify_rank_certificate(M, **c), 1)
        zero = sc.emit_rank_certificate([[0, 0]])
        self.assertEqual(sc.verify_rank_certificate([[0, 0]], **zero), 0)

    def test_refusals_are_refusals(self):
        with self.assertRaises(sc.Refusal):
            sc.verify_certificate([[2]], U=[[2]], L=[[1]], V=[[1]], R=[[1]], D=[[4]])
        with self.assertRaises(sc.Refusal):
            sc.verify_rank_certificate([[1]], r=1, U=[[1]], V=[[1]], L=[[Fraction(1, 2)]], R=[[1]])

    def test_cli_exit_status(self):
        p = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], capture_output=True,
                           text=True, encoding="utf-8")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn('"ok": true', p.stdout)


if __name__ == "__main__":
    unittest.main()
