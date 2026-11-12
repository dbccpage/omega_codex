"""Tests for scripts/check_trace_norm_bloch.py (trace-norm and sign certificates, the trace-zero
dual ball, Heisenberg contraction, difference transport, qubit Bloch maps and the operator
trace-distance quotient over Q(i)). FINITE_COMPUTATION."""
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
SCRIPT = ROOT / "scripts/check_trace_norm_bloch.py"

spec = importlib.util.spec_from_file_location("trace_norm_bloch_check", SCRIPT)
tb = importlib.util.module_from_spec(spec)
sys.modules["trace_norm_bloch_check"] = tb
spec.loader.exec_module(tb)

RESULTS = {r["case"]: r for r in tb.run_cases()}
F = Fraction
N_VALID = sum(r["expect"] == "accept" for r in RESULTS.values())
N_REFUSE = sum(r["expect"] == "refuse" for r in RESULTS.values())


class TraceNormBlochCheckTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    def test_case_counts(self):
        self.assertGreaterEqual(N_VALID, 13)
        self.assertGreaterEqual(N_REFUSE, 50)

    def test_reuses_the_channel_kernel(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertIn("check_exact_channel_kernel.py", src)
        for helper in ("def psd_decision", "def admit_choi", "def mmul", "def choi("):
            self.assertNotIn(helper, src)

    def test_forged_trace_norm_certificate(self):
        Y = tb.mat(tb.PY)
        c = tb.sign_from_spectrum(Y, [-1, 1])
        self.assertEqual(tb.verify_trace_norm_cert(Y, c["P"], c["N"], c["W"]), 2)
        with self.assertRaises(tb.Refusal):  # witness scaled out of the ball
            tb.verify_trace_norm_cert(Y, c["P"], c["N"], tb.scale(2, c["W"]))
        with self.assertRaises(tb.Refusal):  # loose primal split
            tb.verify_trace_norm_cert(Y, tb.madd(c["P"], tb.ident(2)), tb.madd(c["N"], tb.ident(2)), c["W"])

    def test_forged_sign_certificate(self):
        X = tb.rm([[1, 2, 0], [2, 1, 0], [0, 0, -2]])
        good = tb.rm([[0, 1, 0], [1, 0, 0], [0, 0, -1]])
        self.assertEqual(tb.verify_sign_cert(X, good)["norm"], 6)
        for bad in (tb.ident(3), tb.dm([1, -1, -1]), tb.scale(-1, good)):
            with self.assertRaises(tb.Refusal):
                tb.verify_sign_cert(X, bad)

    def test_spectral_diameter_beats_twice_operator_norm(self):
        m = tb.rm([[1, 2, 0], [2, 1, 0], [0, 0, -2]])
        val, X = tb.dual_ball_value(m, [1, 1, 0], [0, 0, 1])
        self.assertEqual(val, 5)
        self.assertEqual(tb.trace(X), tb.G())
        self.assertTrue(tb.within_ball(m, 0, 3))

    def test_plan_rechecker_independent(self):
        x = [3, -1, -2, 0]
        m, plan = tb.nw_plan(x)
        self.assertEqual(tb.verify_plan(x, m, plan), 3)
        with self.assertRaises(tb.Refusal):
            tb.verify_plan(x, m, [(0, 1, 1), (0, 2, 1)])

    def test_surd_values(self):
        self.assertEqual(tb.surd(F(34, 100)), (F(1, 10), 34))
        self.assertEqual(tb.surd(F(9, 4)), (F(3, 2), 1))
        self.assertEqual(tb.surd(0), (F(0), 1))

    def test_bloch_map_matches_kraus_choi(self):
        T, t, ch = tb.bloch_map_from_kraus([tb.dm([5, 3], 5), tb.rm([[0, 4], [0, 0]], 5)])
        self.assertEqual(tb.affine_choi(T, t), tb.choi(ch))
        self.assertEqual(t, [0, 0, F(16, 25)])

    def test_fujiwara_algoet_edge(self):
        self.assertTrue(tb.fujiwara_algoet([F(-1, 3)] * 3))
        self.assertFalse(tb.fujiwara_algoet([F(-1, 3) - F(1, 10 ** 6)] * 3))
        self.assertTrue(tb.fujiwara_algoet([1, -1, -1]))
        self.assertFalse(tb.fujiwara_algoet([1, 1, -1]))

    def test_transport_channel_is_admitted(self):
        Z = tb.mat(tb.PZ)
        J = tb.difference_transport(tb.self_signed(Z), tb.verify_sign_cert(tb.scale(F(1, 2), Z), Z))
        tb.admit_choi(J, 2, 2)
        self.assertEqual(tb.apply_choi(J, 2, 2, Z), tb.scale(F(1, 2), Z))

    def test_k23_gap(self):
        pk = tb.k23_qutrit()
        z3 = tb.zeros(3, 3)
        legs = [tb.scale(F(1, 3), pk["d"][k]) for k in range(3)]
        self.assertEqual(tb.certify(pk, ([z3] * 5, [tb.diag_split(d) for d in pk["d"]]),
                                    (legs + legs, [F(1, 6)] * 6), "trace_zero"), 6)
        m1 = tb.scale(-1, tb.ident(3))
        pot = [z3, m1, m1, m1, m1]
        src = [tb.dm([2, -1, -1], 4), tb.dm([-1, 2, -1], 4), tb.dm([-1, -1, 2], 4)]
        self.assertEqual(tb.certify(pk, (pot, [tb.diag_split(r) for r in tb.residuals(pk, pot)]),
                                    (src + src, [0] * 6), "all_hermitian"), F(9, 2))

    def test_depth_until_below(self):
        self.assertEqual(tb.depth_until_below(F(1, 10), F(1, 1000), 1000), 66)
        self.assertIsNone(tb.depth_until_below(F(1, 10), F(1, 1000), 10))

    def test_script_exit_and_summary(self):
        t = time.monotonic()
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn(f"{N_VALID + N_REFUSE}/{N_VALID + N_REFUSE} cases ok "
                      f"({N_VALID} valid accepted, {N_REFUSE} adversarial refused)", p.stdout)
        self.assertIn("FINITE_COMPUTATION: PASS", p.stdout)
        self.assertLess(time.monotonic() - t, 30)

    def test_script_under_optimize(self):
        p = subprocess.run([sys.executable, "-O", str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)

    def test_script_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0)
        rep = json.loads(p.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(len(rep["cases"]), N_VALID + N_REFUSE)

    def test_source_text_has_no_floats(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", src)
        self.assertNotIn("\nassert ", src)
        self.assertNotIn("    assert ", src)


def _add(name):
    def t(self):
        self.case_ok(name)
    setattr(TraceNormBlochCheckTests, "test_" + name.replace(":", "_").replace("-", "_"), t)


for _name in RESULTS:
    _add(_name)

if __name__ == "__main__":
    unittest.main()
