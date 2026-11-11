"""Tests for scripts/check_tree_dominant_chord.py. FINITE_COMPUTATION, PFP@8050c66."""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_tree_dominant_chord.py"
spec = importlib.util.spec_from_file_location("check_tree_dominant_chord", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RESULT = m.run_checks()


class TreeDominantChordTests(unittest.TestCase):
    def test_pass(self) -> None:
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])

    def test_spanning_tree_counts(self) -> None:
        counts = {g: r["spanning_trees"] for g, r in RESULT["results"]["graphs"].items()}
        self.assertEqual(counts, {"K4": 16, "K33": 81, "Q3": 384, "K5": 125, "Petersen": 2000})

    def test_dual_certificate_on_one_instance(self) -> None:
        name, t, n, edges, tree, w, c = m.instances()[0]
        cert = m.chord_repair(n, edges, tree, w, c)
        self.assertTrue(m.check_dual(n, edges, w, c, cert["dual"], cert["value"]))
        self.assertEqual(cert["value"], m.enumerated_minimum(n, edges, w, c)[0])

    def test_hypothesis_needed(self) -> None:
        n, edges, tree, w, c = m.nondominant_k4()
        with self.assertRaises(m.Refusal) as ctx:
            m.chord_repair(n, edges, tree, w, c)
        self.assertEqual(ctx.exception.code, "R_NOT_TREE_DOMINANT")
        self.assertEqual(RESULT["results"]["nondominant_k4"],
                         {"chord_only_cost": 6, "enumerated_minimum": 1,
                          "reference_minimum": 1})

    def test_reference_minimum_independent_of_shared_helpers(self) -> None:
        for g, row in RESULT["results"]["graphs"].items():
            self.assertEqual(row["reference_agree"], m.TRIALS + 1, g)
        ref = m.load_reference()
        name, t, n, edges, tree, w, c = m.instances()[0]
        cert = m.chord_repair(n, edges, tree, w, c)
        self.assertEqual(m.reference_minimum(ref, n, edges, w, c), cert["value"])

    def test_refusals(self) -> None:
        for row in RESULT["results"]["refusals"]:
            self.assertEqual(row["raised"], row["expected"], row["name"])

    def test_mutated_expectation_fails(self) -> None:
        mut = copy.deepcopy(m.EXPECTED)
        mut["graphs"]["Petersen"]["spanning_trees"] = 2001
        r = m.run_checks(expected=mut)
        self.assertFalse(r["ok"])
        self.assertTrue(any(x["count"] == "Petersen.spanning_trees" for x in r["mismatches"]))

    def test_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
