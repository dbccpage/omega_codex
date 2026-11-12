"""Tests for scripts/check_weyl_heisenberg_wigner.py (exact Weyl-Heisenberg, discrete
Wigner, Clifford and twisted-algebra replays over Q(zeta_N)). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_weyl_heisenberg_wigner.py"

spec = importlib.util.spec_from_file_location("weyl_heisenberg_wigner_check", SCRIPT)
wh = importlib.util.module_from_spec(spec)
sys.modules["weyl_heisenberg_wigner_check"] = wh
spec.loader.exec_module(wh)

RESULTS = {r["case"]: r for r in wh.run_cases()}


class WeylHeisenbergWignerCheckTests(unittest.TestCase):
    def test_every_case_ok(self):
        for name, r in RESULTS.items():
            with self.subTest(case=name):
                self.assertTrue(r["ok"], r["detail"])

    def test_case_counts(self):
        valid = [r for r in RESULTS.values() if r["expect"] == "accept"]
        refuse = [r for r in RESULTS.values() if r["expect"] == "refuse"]
        self.assertEqual(len(valid), 14)
        self.assertEqual(len(refuse), 20)

    def test_field_arithmetic(self):
        F = wh.Field(12)
        z = F.zeta(1)
        self.assertEqual(F.power(z, 12), F.one())
        self.assertNotEqual(F.power(z, 6), F.one())
        self.assertEqual(F.mul(z, F.conj(z)), F.one())
        self.assertTrue(F.has_order(z, 12))
        self.assertFalse(F.has_order(F.zeta(2), 12))
        self.assertEqual(wh.Z8.mul(wh.SQRT2, wh.SQRT2), wh.Z8.rat(2))

    def test_qutrit_magic_values(self):
        F, w, ops = wh._qutrit()
        magic = [F.one(), F.one(), F.neg(F.one())]
        tab = wh.rational_table(F, wh.wigner_vec(w, magic, ops))
        self.assertEqual(tab[(0, 0)], Fraction(-1, 9))
        self.assertEqual(tab[(1, 0)], Fraction(-1, 9))
        self.assertEqual(tab[(2, 0)], Fraction(3, 9))
        self.assertEqual(sum(abs(v) for v in tab.values()), Fraction(13, 9))
        self.assertTrue(all(type(v) in (int, Fraction) for v in tab.values()))

    def test_gross_origin_value(self):
        F, w, ops = wh._gross5()
        t = wh.wigner_rho(w, wh._magic5(F), ops)
        self.assertEqual(t[(0, 0)], F.rat(Fraction(-1, 5)))

    def test_twisted_radical_sizes(self):
        F6 = wh.Field(6)
        sizes = [len(wh.twisted_algebra(F6, wh.square_group(6), wh._sixth_alpha(F6, k))[1])
                 for k in range(6)]
        self.assertEqual(sizes, [36, 1, 4, 9, 4, 1])

    def test_sp2_closure_from_one_generator_is_smaller(self):
        h2 = wh.symplectic(1, [0, 1, 1, 0])
        g = wh.closure([h2], (1, 0, 0, 1), lambda a, b: wh.f2_mul(a, b, 2), lambda m: m, 6)
        self.assertEqual(len(g), 2)

    def test_closure_bound_refuses(self):
        h, s = wh.hadamard(), wh.phase_gate()
        key = lambda m: tuple(x for r in m for x in r)
        with self.assertRaises(wh.Refusal):
            wh.closure([h, s], wh.meye(wh.Z8, 2), lambda a, b: wh.mm(wh.Z8, a, b), key, 191)

    def test_char_p_exact_integer_form(self):
        C = wh.char_p_model(5)
        self.assertEqual([C[i][i] for i in range(5)], [1, 1, 1, 1, -4])

    def test_heisenberg_wrong_action_fails(self):
        # the group law with the trivial central character still holds (c = 0)
        self.assertTrue(wh.heis_law(3, 0))
        with self.assertRaises(wh.Refusal):
            wh.heis_law(3, 2, half=False)

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], capture_output=True,
                             text=True, encoding="utf-8", timeout=600)
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")


    def test_tampered_value_fails_under_optimize(self):
        # Under -O a bare assert is skipped; the explicit checks still reject a flipped residual.
        code = (
            "import importlib.util, sys\n"
            "spec = importlib.util.spec_from_file_location('wh_opt', sys.argv[1])\n"
            "wh = importlib.util.module_from_spec(spec); spec.loader.exec_module(wh)\n"
            "assert False, 'asserts are live'\n"
            "orig = wh.residual\n"
            "wh.residual = lambda Q, P, lam: [[-x for x in r] for r in orig(Q, P, lam)]\n"
            "try:\n"
            "    wh.case_ccr_defect()\n"
            "except wh.CheckFailed:\n"
            "    print('rejected')\n"
            "else:\n"
            "    print('accepted')\n"
        )
        out = subprocess.run([sys.executable, "-B", "-O", "-c", code, str(SCRIPT)],
                             capture_output=True, text=True, encoding="utf-8", timeout=120)
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        self.assertEqual(out.stdout.strip(), "rejected", out.stdout + out.stderr)

    def test_no_bare_assert_in_script(self):
        import ast
        tree = ast.parse(SCRIPT.read_text(encoding="utf-8"))
        self.assertFalse([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)])


if __name__ == "__main__":
    unittest.main()
