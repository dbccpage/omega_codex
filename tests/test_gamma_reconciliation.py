"""Tests for scripts/check_gamma_reconciliation.py (Gamma reconciliation certificates, residual
splitting, the closure premium and the repair-policy refutation). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_gamma_reconciliation.py"

spec = importlib.util.spec_from_file_location("check_gamma_reconciliation", SCRIPT)
gr = importlib.util.module_from_spec(spec)
sys.modules["check_gamma_reconciliation"] = gr
spec.loader.exec_module(gr)

RESULTS = {r["case"]: r for r in gr.run_cases()}


class GammaReconciliationTests(unittest.TestCase):
    def test_every_case_ok(self):
        bad = [(n, r["detail"]) for n, r in RESULTS.items() if not r["ok"]]
        self.assertEqual(bad, [])
        self.assertGreaterEqual(sum(r["expect"] == "accept" for r in RESULTS.values()), 1)
        self.assertGreaterEqual(sum(r["expect"] == "refuse" for r in RESULTS.values()), 2)

    def test_quotient_values(self):
        p = gr.duplicated()
        self.assertEqual((p.raw([1]), p.quotient([1])["value"]), (2, 1))
        pw = gr.duplicated((2, 3))
        self.assertEqual((pw.raw([1]), pw.quotient([1])["value"]), (5, 3))

    def test_farkas_gap_witness(self):
        x, u, gap = gr.duplicated().verify_vertex_farkas(**gr.DUP_FARKAS)
        self.assertEqual((x, u, gap), ([1], [-1], (2, 1)))

    def test_vertex_table_needs_every_sign(self):
        p = gr.opposite()
        p.verify_vertex_table(gr.OPP_TABLE)
        for drop in range(4):
            with self.assertRaises(gr.Refusal):
                p.verify_vertex_table(gr.OPP_TABLE[:drop] + gr.OPP_TABLE[drop + 1:])

    def test_line2_norms_and_four_thirds(self):
        norms = [gr.verify_splitting(gr.line2(h), [1, 1]) for h in (0, Fraction(1, 2), 1, 2, -1)]
        self.assertEqual(norms, [1, 1, 1, 3, 3])
        self.assertEqual(gr.verify_splitting(gr.line3_uniform(), [1, 1, 1]), Fraction(4, 3))
        for tau in (Fraction(0), Fraction(1), Fraction(1333, 1000), Fraction(4, 3) - Fraction(1, 10 ** 6)):
            self.assertLess(gr.verify_farkas(gr.thirteen_rows(tau), [1] * 13), 0)
        with self.assertRaises(gr.Refusal):
            gr.verify_farkas(gr.thirteen_rows(Fraction(4, 3)), [1] * 13)

    def test_closure_premium(self):
        r = gr.solve_window(gr.carrier(*gr.PREMIUM), gr.PREMIUM_OMEGA)
        self.assertEqual((r["v_star"], r["v_closed"], r["premium"]), (4, Fraction(16, 3), Fraction(4, 3)))
        self.assertEqual(r["status"], "ActiveClosureFailure")
        # With unit pendant weights the pendant cycle is cheap and v* drops below 4.
        cheap = (4, [(0, 1, 1), (1, 2, 1), (2, 0, 1), (0, 3, 1), (3, 1, 1)], [(0, 1, 2)])
        rc = gr.solve_window(gr.carrier(*cheap), gr.PREMIUM_OMEGA)
        self.assertLess(rc["v_star"], 4)

    def test_review_counterexample(self):
        r = gr.solve_window(gr.carrier(*gr.REVIEW), gr.REVIEW_OMEGA)
        self.assertEqual((r["v_star"], r["v_closed"], r["b1"], r["status"]), (3, 3, 2, "ClosedResidual"))

    def test_policy(self):
        self.assertEqual(gr.one_cell(32)["phi"], Fraction(1, 2 ** 32))
        with self.assertRaises(gr.Refusal):
            gr.r_cl(0, 0)

    def test_no_uniform_decrement_for_every_epsilon(self):
        # Far below any fixed step window: the refusing step is computed from epsilon.
        for eps in (Fraction(1, 10 ** 9), Fraction(1, 2 ** 41), Fraction(3, 2 ** 200), Fraction(5, 7), 3):
            with self.assertRaises(gr.Refusal) as ctx:
                gr.uniform_decrement(eps)
            msg = str(ctx.exception)
            self.assertTrue(msg.startswith("no uniform decrement"), msg)
            n = int(msg.rsplit("step ", 1)[1])
            drop = gr.one_cell_phi(n) - gr.one_cell_phi(n + 1)
            self.assertLess(drop, eps)
            self.assertLess(gr.one_cell_phi(n + 1), gr.one_cell_phi(n))

    def test_each_refusal_fires_its_own_guard(self):
        refusals = [r for r in RESULTS.values() if r["expect"] == "refuse"]
        self.assertGreaterEqual(len(refusals), 60)
        self.assertEqual([r["case"] for r in refusals if not r["detail"].startswith("refused: ")], [])

    def test_sandwich_needs_image_condition(self):
        with self.assertRaises(gr.Refusal) as ctx:
            gr.sandwich_bounds([[0]], [[0]], [1], [1], Fraction(1))
        self.assertIn("left inequality", str(ctx.exception))
        self.assertEqual(gr.sandwich(gr.line2(2), [1, 1], [1, 0]), (1, 3, 3))

    def test_sign_vectors_refuse_bools(self):
        with self.assertRaises(gr.Refusal):
            gr.opposite().target((True, False))
        self.assertEqual(gr.opposite().target((1, -1)), [0])

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], capture_output=True,
                             text=True, encoding="utf-8", cwd=ROOT)
        self.assertEqual(out.returncode, 0, out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")


if __name__ == "__main__":
    unittest.main()
