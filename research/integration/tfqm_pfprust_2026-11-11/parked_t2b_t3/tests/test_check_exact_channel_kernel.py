"""Tests for scripts/check_exact_channel_kernel.py (weighted Kraus admission, Choi matrices,
Hermitian LDL* and congruence PSD certificates, dilations, instruments, densities, the
channel census and ancilla capacity over Q(i)). FINITE_COMPUTATION."""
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
SCRIPT = ROOT / "scripts/check_exact_channel_kernel.py"

spec = importlib.util.spec_from_file_location("exact_channel_kernel_check", SCRIPT)
ck = importlib.util.module_from_spec(spec)
sys.modules["exact_channel_kernel_check"] = ck
spec.loader.exec_module(ck)

RESULTS = {r["case"]: r for r in ck.run_cases()}
F = Fraction
N_VALID = sum(r["expect"] == "accept" for r in RESULTS.values())
N_REFUSE = sum(r["expect"] == "refuse" for r in RESULTS.values())


class ExactChannelKernelCheckTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    # -- direct assertions
    def test_case_counts(self):
        self.assertGreaterEqual(N_VALID, 19)
        self.assertGreaterEqual(N_REFUSE, 37)

    def test_ldl_witness_recomputed_from_matrix(self):
        A = ck.mat([[1, 2], [2, 1]])
        d = ck.psd_decision(A)
        self.assertFalse(d["psd"])
        self.assertEqual(ck.hform(A, d["vector"]), ck.G(-3))
        self.assertTrue(ck.verify_negative(A, d["vector"], -3))
        with self.assertRaises(ck.Refusal):
            ck.verify_negative(A, d["vector"], -2)

    def test_ldl_certificate_rebuilds_matrix(self):
        A = ck.mat([[2, ck.G(1, 1)], [ck.G(1, -1), 3]])
        d = ck.psd_decision(A)
        self.assertTrue(d["psd"])
        self.assertEqual(ck.mmul(ck.mmul(d["L"], ck.diag(d["D"])), ck.adj(d["L"])), A)
        tampered = [row[:] for row in d["L"]]
        tampered[1][0] = ck.G(1)
        with self.assertRaises(ck.Refusal):
            ck.verify_psd_cert(A, tampered, d["D"])

    def test_leading_minor_trap(self):
        trap = ck.diag([0, 2, -1])
        self.assertFalse(ck.psd_decision(trap)["psd"])
        self.assertFalse(ck.decide_psd(trap)["psd"])

    def test_congruence_shear_on_zero_diagonal(self):
        inn, S, D = ck.inertia(ck.mat([[0, 1], [1, 0]]))
        self.assertEqual(inn, (1, 1, 0))
        self.assertEqual(sorted(D), [F(-1, 2), 2])
        self.assertNotEqual(ck.gdet(S), ck.G())

    def test_tp_defect_is_exact(self):
        with self.assertRaises(ck.Refusal):
            ck.unit_kraus(2, 2, [ck.diag([1, 1 - ck.TINY])])
        ch = ck.unit_kraus(2, 2, [ck.diag([1, 1])])
        self.assertEqual(ck.kraus_rank(ch), 1)

    def test_choi_index_convention(self):
        ch = ck.unit_kraus(2, 3, [[[1, 0], [0, 1], [0, 0]]])
        J = ck.choi(ch)
        self.assertEqual(J[0][4], ck.G(1))
        self.assertEqual(ck.partial_trace_out(J, 2, 3), ck.ident(2))

    def test_choi_to_kraus_matches_rank(self):
        ch = ck.depolarizing_qubit(F(1, 5))
        mn = ck.kraus_from_choi(ck.choi(ch), 2, 2)
        self.assertEqual(len(mn["terms"]), 4)
        self.assertTrue(ck.same_channel(mn, ch))

    def test_plain_stinespring_needs_rational_squares(self):
        with self.assertRaises(ck.Refusal):
            ck.stinespring(ck.depolarizing_qubit(F(1, 5)))
        V = ck.stinespring(ck.depolarizing_qubit(1))
        self.assertTrue(ck.verify_isometry(V))

    def test_square_split(self):
        cs = ck.square_split(F(17, 20), 1000)
        self.assertEqual(sum(c * c for c in cs), F(17, 20))
        self.assertLessEqual(len(cs), 4)

    def test_rechecker_refuses_negative_weight_family(self):
        with self.assertRaises(ck.Refusal):
            ck.verify_kraus_tp(2, 2, [(2, ck.ident(2)), (-1, ck.ident(2))])
        self.assertTrue(ck.verify_kraus_tp(2, 2, [(F(1, 2), ck.ident(2)), (F(1, 2), ck.ident(2))]))

    def test_rechecker_refuses_nonpositive_metric(self):
        for metric in ([2, -1], [1, 0]):
            with self.assertRaises(ck.Refusal):
                ck.verify_isometry([[1, 0], [1, 0], [0, 1], [0, 1]], metric)
        self.assertTrue(ck.verify_isometry([[1, 0], [1, 0], [0, 1], [0, 1]], [F(1, 2), F(1, 2)]))

    def test_congruence_certificate_det_is_unit(self):
        S, D = ck.congruence(ck.mat([[2, 1], [1, 3]]))
        self.assertIn(ck.gdet(S), (ck.G(1), ck.G(-1)))
        self.assertTrue(ck.verify_congruence([[2, 1], [1, 3]], S, D))

    def test_density_refuses_float(self):
        with self.assertRaises(ck.Refusal):
            ck.admit_density([[0.5, 0], [0, 0.5]])

    def test_ancilla_known_values(self):
        c = ck.ancilla_capacity([(1, [F(9, 14), F(4, 14), F(1, 14)])], [2])
        self.assertEqual((c["purity"], c["rank"], c["distance"]), (F(85, 98), 2, F(1, 14)))

    # -- script as a whole
    def test_script_exit_and_summary(self):
        t = time.monotonic()
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn(f"{N_VALID + N_REFUSE}/{N_VALID + N_REFUSE} cases ok "
                      f"({N_VALID} valid accepted, {N_REFUSE} adversarial refused)", p.stdout)
        self.assertIn("FINITE_COMPUTATION: PASS", p.stdout)
        self.assertLess(time.monotonic() - t, 30)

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


def _add(name):
    def t(self):
        self.case_ok(name)
    setattr(ExactChannelKernelCheckTests, "test_" + name.replace(":", "_").replace("-", "_"), t)


for _name in RESULTS:
    _add(_name)

if __name__ == "__main__":
    unittest.main()
