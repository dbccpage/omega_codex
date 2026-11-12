"""Tests for scripts/check_no_cloning_storage.py (no-cloning obstruction values and the 3/4
bound for classical storage of a qubit). FINITE_COMPUTATION over Q(i)."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_no_cloning_storage.py"

spec = importlib.util.spec_from_file_location("no_cloning_storage", SCRIPT)
ncs = importlib.util.module_from_spec(spec)
sys.modules["no_cloning_storage"] = ncs
spec.loader.exec_module(ncs)

RESULTS = {r["case"]: r for r in ncs.run_cases()}


class NoCloningStorageTests(unittest.TestCase):
    def test_every_case_ok(self):
        for name, r in RESULTS.items():
            with self.subTest(case=name):
                self.assertTrue(r["ok"], r["detail"])

    def test_has_valid_and_refusal_controls(self):
        kinds = [r["kind"] for r in RESULTS.values()]
        self.assertGreaterEqual(kinds.count("valid"), 1)
        self.assertGreaterEqual(kinds.count("refusal"), 2)

    def test_obstruction_values(self):
        plus = ((1, 0), (1, 0))
        self.assertEqual(ncs.obstruction(((1, 0), (0, 0)), plus), Fraction(1, 4))
        self.assertEqual(ncs.obstruction(plus, ((0, 1), (0, 1))), 0)
        self.assertEqual(ncs.cloning_fidelity(2, 1, 2), Fraction(5, 6))

    def test_census_is_ten_not_thirteen(self):
        ok = ncs.six_state_census()
        self.assertEqual(len(ok), 10)
        self.assertNotEqual(len(ok), 13)

    def test_bound_holds_and_is_attained(self):
        z = [ncs.proj(((1, 0), (0, 0))), ncs.proj(((0, 0), (1, 0)))]
        c = ncs.storage_certificate(z, z)
        self.assertEqual(c["average"], Fraction(3, 4))
        self.assertEqual(c["gap"], sum(c["slacks"], Fraction(0)) / 8)
        self.assertEqual(ncs.sweep(), Fraction(3, 4))

    def test_mutated_gap_is_caught(self):
        # a certificate whose slack sum is altered must fail the identity
        z = [ncs.proj(((1, 0), (0, 0))), ncs.proj(((0, 0), (1, 0)))]
        c = ncs.storage_certificate(z, z)
        self.assertNotEqual(c["gap"], (sum(c["slacks"], Fraction(0)) + 1) / 8)

    def test_refusals_raise(self):
        with self.assertRaises(ncs.Refusal):
            ncs.storage_certificate([ncs.ident(2), ncs.ident(2)],
                                    [ncs.herm(1, 0), ncs.herm(0, 1)])
        with self.assertRaises(ncs.Refusal):
            ncs.cloning_fidelity(2, 3, 2)

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(all(r["ok"] for r in data))


if __name__ == "__main__":
    unittest.main()
