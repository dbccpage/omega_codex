"""Tests for scripts/check_signature_census.py (brute-force replay of the retention and
functional signature censuses). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_signature_census.py"

spec = importlib.util.spec_from_file_location("signature_census", SCRIPT)
sc = importlib.util.module_from_spec(spec)
sys.modules["signature_census"] = sc
spec.loader.exec_module(sc)

RESULTS = {r["case"]: r for r in sc.run_cases()}


class SignatureCensusTests(unittest.TestCase):
    def test_every_case_passes(self):
        for name, r in RESULTS.items():
            with self.subTest(case=name):
                self.assertTrue(r["ok"], r["detail"])

    def test_counts(self):
        self.assertEqual(sum(map(sc.rcrit, sc.ALL_R)), 19)
        self.assertEqual(sum(map(sc.fcrit, sc.ALL_F)), 20)
        self.assertEqual(sum(1 for s in sc.ALL_R if not s[0] and sc.rcrit(s)), 1)
        self.assertEqual(sum(1 for s in sc.ALL_R if s[0] and not s[5] and sc.rcrit(s)), 4)
        self.assertEqual(sum(1 for s in sc.ALL_F if not s[4] and not s[0]), 8)
        self.assertEqual(sum(1 for s in sc.ALL_F if s[0] and s[1] and not s[2]), 4)

    def test_valid_control(self):
        # cycle on three states, raw [0,0,1]: dynamics separate states 0 and 1
        sig = sc.retention_signature([0, 0, 1], [0, 0, 1], [[1, 2, 0]])
        self.assertEqual(sig, (True, True, False, False, True, True))
        self.assertTrue(sc.rcrit(sig))
        # same reports with identity dynamics: not minimal
        sig = sc.retention_signature([0, 0, 1], [0, 0, 1], [[0, 1, 2]])
        self.assertEqual(sig, (True, True, False, False, False, False))

    def test_obstructed_signatures_are_never_seen(self):
        _small, seen_r, bad_r = sc.search_retention()
        seen_f, bad_f = sc.search_functional()
        self.assertEqual(bad_r, [])
        self.assertEqual(bad_f, [])
        # observable, no tolerance, not minimal; inactive and not reversible
        for sig in [(True, True, True, False, False, True), (True, False, True, False, True, False)]:
            self.assertFalse(sc.rcrit(sig))
            self.assertNotIn(sig, seen_r)
        # linked, presentation-stable, report-unstable; no blind spot and not linked
        for sig in [(True, True, False, True, True), (False, False, False, False, False)]:
            self.assertFalse(sc.fcrit(sig))
            self.assertNotIn(sig, seen_f)
        # the search finds exactly the accepted tuples, so every rejected tuple is unseen
        self.assertEqual(seen_r, {s for s in sc.ALL_R if sc.rcrit(s)})
        self.assertEqual(seen_f, {s for s in sc.ALL_F if sc.fcrit(s)})

    def test_witness_tables_read_from_lean_source(self):
        text = sc.LEAN_SOURCE.read_text(encoding="utf-8")
        self.assertEqual(len(sc.parse_lean_table("rreports", text)), 8)
        self.assertEqual(len(sc.parse_lean_table("fdata", text)), 10)
        self.assertEqual(sc.lookup(sc.parse_lean_table("rreports", text), (True, False, True)),
                         ([0, 0, 1, 2], [0, 0, 1]))
        for rule in sc.LEAN_RULES:
            self.assertEqual(text.count(rule), 1, rule)
        # a changed Lean table entry is seen by the replay
        old = "| true, true, false, true => ([0, 0, 0], [2, 2, 2])"
        self.assertEqual(text.count(old), 1)
        mutated = text.replace(old, "| true, true, false, true => ([0, 0, 1], [2, 2, 2])")
        sig = (True, False, True, True, True)
        self.assertEqual(sc.functional_signature(*sc.lean_fwit(sig, text)), sig)
        self.assertNotEqual(sc.functional_signature(*sc.lean_fwit(sig, mutated)), sig)
        with self.assertRaises(ValueError):
            sc.parse_lean_table("no_such_table", text)

    def test_refusals(self):
        with self.assertRaises(ValueError):
            sc.retention_signature([0, 0], [0, 1], [[0, 1]])
        with self.assertRaises(ValueError):
            sc.functional_signature([0], [0], [1], [0])
        with self.assertRaises(ValueError):
            sc.implication_countermodel("retention", [], (6, True))
        with self.assertRaises(ValueError):
            sc.retention_signature([True, 0], [0, 0], [[0, 1]])

    def test_implication_countermodel_is_accepted(self):
        sig = sc.implication_countermodel("retention", [(1, True)], (2, True))
        self.assertTrue(sc.rcrit(sig))
        self.assertIsNone(sc.implication_countermodel("functional", [(0, True), (1, True)], (2, True)))

    def test_mutated_witness_table_detected(self):
        raw, rec, cols = sc.lean_rwit((True, True, False, True, True, True))
        cols = [[x for x in range(len(raw))]]  # identity dynamics loses minimality
        self.assertNotEqual(sc.retention_signature(raw, rec, cols),
                            (True, True, False, True, True, True))

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")


if __name__ == "__main__":
    unittest.main()
