"""Tests for scripts/check_contextuality_beyond_chsh.py (Fine converse on 2x2 pair data,
Farkas replay, L1-hull and packing receipts, coboundaries, parity cycles, the F2 parity
decision, Mermin signs and gcd obstructions). FINITE_COMPUTATION."""
from __future__ import annotations

import ast
import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_contextuality_beyond_chsh.py"

spec = importlib.util.spec_from_file_location("contextuality_beyond_chsh", SCRIPT)
cc = importlib.util.module_from_spec(spec)
sys.modules["contextuality_beyond_chsh"] = cc
spec.loader.exec_module(cc)

RESULTS = {r["case"]: r for r in cc.run_cases()}


class ContextualityBeyondChshTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    # -- direct assertions
    def test_fine_converse_on_isotropic_boxes(self):
        for v, local in ((Fraction(1, 2), True), (Fraction(3, 5), False), (Fraction(1), False)):
            r = cc.construct_extension(cc.isotropic(v))
            self.assertEqual(r["kind"] == "extension", local, v)
        r = cc.construct_extension(cc.isotropic(Fraction(1, 2)))
        cc.verify_extension(cc.isotropic(Fraction(1, 2)), r["weights"])

    def test_facets_match_intervals_on_pr_mixtures(self):
        local = [Fraction(1, 4)] * 16
        for t in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1)):
            p = [(1 - t) * a + t * b for a, b in zip(local, cc.pr_variant(8))]
            ok = all(cc.facet(p, m) <= 2 for m in cc.FACET_MASKS)
            lo, hi, a, b = cc.separator(p)
            self.assertEqual(ok, a <= b, t)
            self.assertEqual(ok, t <= Fraction(1, 2), t)

    def test_farkas_bound_value(self):
        e = cc.isotropic(Fraction(3, 5))
        rows, rhs = cc.farkas_rows(e)
        eta = cc.chsh_farkas(e)
        cc.verify_farkas(rows, rhs, eta)
        self.assertEqual(sum(b * x for b, x in zip(rhs, eta)), Fraction(-2, 5))

    def test_mermin_peres_f2(self):
        r = cc.cech_f2(9, cc.MP_CTXS, [0, 0, 0, 0, 0, 1])
        self.assertEqual((r["incidence_rank"], r["delta0_rank"], r["delta0_augmented_rank"]),
                         (5, 8, 9))
        self.assertEqual(r["coker_delta0_dim"], 1)
        self.assertIsNone(r["global_section"])

    def test_lean_literals_are_read(self):
        self.assertEqual(cc.lean_literal("noisyQuarter")[:4], [7, 1, 1, 7])
        with self.assertRaises(cc.Refusal):
            cc.lean_literal("noSuchLiteral")

    def test_float_refused(self):
        with self.assertRaises(cc.Refusal):
            cc.validate_pairs([0.25] * 16)

    # -- script as a whole
    def test_script_exit_and_summary(self):
        t = time.monotonic()
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("33/33 cases ok (16 valid accepted, 17 adversarial refused)", p.stdout)
        self.assertLess(time.monotonic() - t, 30)

    def test_script_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0)
        rep = json.loads(p.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(len(rep["cases"]), 33)

    def test_no_bare_assert_in_script(self):
        # expected values must be checked by need(), which `python3 -O` does not remove
        tree = ast.parse(SCRIPT.read_text(encoding="utf-8"))
        self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])

    def _run_tampered_optimized(self, lean_edit=None, script_edit=None):
        tmp = Path(tempfile.mkdtemp())
        try:
            (tmp / "scripts").mkdir()
            (tmp / "lean4/WitnessedDifference").mkdir(parents=True)
            shutil.copy(ROOT / "scripts/check_cycle_balance_phi1.py", tmp / "scripts")
            text = SCRIPT.read_text(encoding="utf-8")
            lean = cc.LEAN.read_text(encoding="utf-8")
            if script_edit:
                self.assertEqual(text.count(script_edit[0]), 1)
                text = text.replace(*script_edit)
            if lean_edit:
                self.assertEqual(lean.count(lean_edit[0]), 1)
                lean = lean.replace(*lean_edit)
            (tmp / "scripts" / SCRIPT.name).write_text(text, encoding="utf-8")
            (tmp / "lean4/WitnessedDifference" / cc.LEAN.name).write_text(lean, encoding="utf-8")
            return subprocess.run([sys.executable, "-O", str(tmp / "scripts" / SCRIPT.name)],
                                  capture_output=True, text=True, encoding="utf-8", cwd=str(tmp))
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def test_optimized_run_untampered_passes(self):
        p = self._run_tampered_optimized()
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)

    def test_optimized_run_refuses_tampered_lean_literal(self):
        p = self._run_tampered_optimized(lean_edit=(
            "def noisyQuarter : Nat → Int := fn [7, 1,", "def noisyQuarter : Nat → Int := fn [9, 1,"))
        self.assertEqual(p.returncode, 1, p.stdout)
        self.assertIn("FAIL valid:lean_fixture_literals", p.stdout)

    def test_optimized_run_refuses_tampered_expectation(self):
        p = self._run_tampered_optimized(script_edit=(
            "need((d_pr, d_q, d_h) == (2, 1, 0)", "need((d_pr, d_q, d_h) == (3, 1, 0)"))
        self.assertEqual(p.returncode, 1, p.stdout)
        self.assertIn("FAIL valid:l1_hull_receipts", p.stdout)

    def test_optimized_run_refuses_tampered_mermin_operator(self):
        p = self._run_tampered_optimized(script_edit=(
            '"YX", "ZZ"]', '"YX", "XX"]'))
        self.assertEqual(p.returncode, 1, p.stdout)
        self.assertIn("FAIL valid:mermin_matrices", p.stdout)

    def test_source_text_has_no_floats(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", src)


def _add(name):
    def t(self):
        self.case_ok(name)
    setattr(ContextualityBeyondChshTests, "test_" + name.replace(":", "_"), t)


for _name in RESULTS:
    _add(_name)

if __name__ == "__main__":
    unittest.main()
