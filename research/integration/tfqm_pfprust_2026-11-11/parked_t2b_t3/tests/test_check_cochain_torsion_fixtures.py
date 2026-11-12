"""Tests for scripts/check_cochain_torsion_fixtures.py (the UD_2(G) census over Q and F2,
the Z/2 torsion of H_1(UD_2(K5)), and the independent certificate checker).
FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_cochain_torsion_fixtures.py"

spec = importlib.util.spec_from_file_location("cochain_torsion_fixtures", SCRIPT)
ct = importlib.util.module_from_spec(spec)
sys.modules["cochain_torsion_fixtures"] = ct
spec.loader.exec_module(ct)

RESULTS = {r["case"]: r for r in ct.run_cases()}


class CochainTorsionFixturesTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    def test_every_case_ok(self):
        for name in RESULTS:
            with self.subTest(case=name):
                self.case_ok(name)

    def test_case_counts(self):
        valid = [r for r in RESULTS.values() if r["expect"] == "accept"]
        refuse = [r for r in RESULTS.values() if r["expect"] == "refuse"]
        self.assertEqual(len(valid), 6)
        self.assertGreaterEqual(len(refuse), 2)
        self.assertEqual(len(refuse), 18)

    def test_k5_values(self):
        out = ct.census(*ct.GRAPHS["K5"])
        self.assertEqual(out["cells"], [10, 30, 15])
        self.assertEqual((out["Q"]["rank_d2"], out["F2"]["rank_d2"]), (15, 14))
        self.assertEqual((out["Q"]["betti"], out["F2"]["betti"]), ([1, 6, 0], [1, 7, 1]))
        self.assertEqual(out["invariant_factors"], [1] * 14 + [2])
        self.assertEqual(out["torsion"], [2])
        self.assertEqual(out["euler"], -5)
        self.assertEqual(out["skeleton_b1"], 21)
        self.assertTrue(ct.verify_certificate(5, ct.GRAPHS["K5"][1], out, out["d1"], out["d2"],
                                              out["certificates"]))

    def test_small_graph_values(self):
        for name, b1 in (("P3", 0), ("K13", 1), ("C4", 1), ("K4", 4)):
            out = ct.census(*ct.GRAPHS[name])
            self.assertEqual(out["Q"]["betti"][1], b1, name)
            self.assertEqual(out["F2"]["betti"][1], b1, name)
            self.assertEqual(out["torsion"], [], name)

    def test_d1_d2_zero_for_every_census_graph(self):
        for name, (n, edges) in ct.GRAPHS.items():
            out = ct.census(n, edges)
            if out["cells"][2]:
                prod = ct.mat_mul(out["d1"], out["d2"])
                self.assertFalse(any(any(r) for r in prod), name)

    def test_torsion_certificate_shape(self):
        out = ct.census(*ct.GRAPHS["K5"])
        (t,) = out["certificates"]["torsion"]
        d2c = ct.mat_vec(out["d2"], t["c"])
        self.assertEqual(d2c, [2 * x for x in t["z"]])
        self.assertEqual(ct.dot(t["u"], t["z"]) % 2, 1)

    def test_checker_does_not_call_builder(self):
        out = ct.census(*ct.GRAPHS["K5"])
        saved = (ct.census, ct.build_ud2, ct.snf, ct.rank_certificate)

        def boom(*_a, **_k):
            raise AssertionError("checker called the builder")
        try:
            ct.census = ct.build_ud2 = ct.snf = ct.rank_certificate = boom
            self.assertTrue(ct.verify_certificate(5, ct.GRAPHS["K5"][1], out, out["d1"],
                                                  out["d2"], out["certificates"]))
        finally:
            ct.census, ct.build_ud2, ct.snf, ct.rank_certificate = saved

    def test_reuses_cycle_balance_snf(self):
        self.assertIs(ct.snf, ct._cb.snf)
        self.assertIs(ct.verify_snf, ct._cb.verify_snf)
        self.assertIs(ct.rank_exact, ct._cb.rank_exact)

    def test_refusals_named(self):
        for name in ("refusal:claimed_k5_rank_q_7", "refusal:forged_torsion_cocycle",
                     "refusal:forged_rank_minor", "refusal:loop"):
            self.case_ok(name)
            self.assertTrue(RESULTS[name]["detail"].startswith("refused"), name)

    def test_cli_json(self):
        proc = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                              capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["label"], "FINITE_COMPUTATION")
        self.assertTrue(data["ok"])


if __name__ == "__main__":
    unittest.main()
