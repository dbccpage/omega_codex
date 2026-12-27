"""EPIC000 A4 — frozen held-out graph: encoding, generation, drift.

These tests cover the Python side of the A4 run: the pinned input
hash, the frozen encoding's coverage counts, the mechanical
generation (forward chaining, cross-checked by this suite's own
exhaustive enumeration — a recomputation, not the reviewer's frozen
reference), and byte-identical regeneration of the committed
certificates and Lean module. The Lean-side verdicts live in
``fm/lean/AlephIR/A4Cases.lean`` and ``tests/A4CaseChecks.lean`` and
are exercised by ``a4/run_a4.py``; one test below runs the checks
file when a built A4Cases olean and a Lean toolchain are available,
and skips otherwise.

AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
A4 = ROOT / "a4"
REPO = ROOT.parents[1]
sys.path.insert(0, str(A4))

import generate_a4  # noqa: E402


class TestFrozenInput(unittest.TestCase):
    def test_input_hash_is_the_frozen_one(self):
        raw = (A4 / "A4-input.json").read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(),
                         generate_a4.INPUT_SHA256)
        self.assertTrue(raw.endswith(b"\n"))
        self.assertEqual(raw.count(b"\n"), 1)

    def test_input_fields(self):
        data = generate_a4.load_input()
        self.assertEqual(data["vertices"], 15)
        self.assertEqual(data["seeds"], [1, 6, 12])
        self.assertEqual(data["threshold"], 2)
        self.assertEqual(data["goal"], 13)
        self.assertEqual(len(data["edges"]), 26)
        self.assertEqual(data["cases"], {"A": [], "B": [[2, 5]]})


class TestEncoding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = generate_a4.load_input()

    def test_coverage_counts(self):
        a = generate_a4.build_case(self.data, "A")
        b = generate_a4.build_case(self.data, "B")
        self.assertEqual((a["edge_count"], a["rule_count"]), (26, 69))
        self.assertEqual((b["edge_count"], b["rule_count"]), (25, 64))

    def test_rules_sorted_and_facts_are_seeds(self):
        for case in ("A", "B"):
            enc = generate_a4.build_case(self.data, case)
            keys = [(w, prem[0], prem[1]) for prem, w in enc["rules"]]
            self.assertEqual(keys, sorted(keys))
            self.assertEqual(enc["theory"]["facts"], [1, 6, 12])
            self.assertEqual(enc["theory"]["atoms"],
                             [f"v{i}" for i in range(15)])
            self.assertEqual(enc["goal"], 13)


class TestGeneration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certs = generate_a4.generate(generate_a4.load_input())

    def test_answers(self):
        self.assertEqual(self.certs["cases"]["A"]["answer"], "yes")
        self.assertEqual(self.certs["cases"]["B"]["answer"], "no")
        self.assertEqual(self.certs["cases"]["A"]["certificate"]["kind"],
                         "proof")
        self.assertEqual(self.certs["cases"]["B"]["certificate"]["kind"],
                         "countermodel")

    def test_case_a_proof_shape(self):
        cert = self.certs["cases"]["A"]["certificate"]
        self.assertEqual(len(cert["steps"]), 15)
        self.assertEqual(cert["steps"][-1]["conclusion"], 13)
        self.assertEqual([s["conclusion"] for s in cert["steps"][:3]],
                         [1, 6, 12])
        self.assertTrue(all(s["rule"] is None for s in cert["steps"][:3]))

    def test_case_b_countermodel_shape(self):
        cert = self.certs["cases"]["B"]["certificate"]
        closure = self.certs["cases"]["B"]["least_closure"]
        # least_closure is recorded in derivation order.
        self.assertEqual(sorted(closure), [1, 2, 4, 6, 7, 8, 10, 11, 12, 14])
        self.assertEqual(cert["values"],
                         [v in set(closure) for v in range(15)])
        self.assertFalse(cert["values"][13])

    def test_exhaustive_cross_check_agrees(self):
        # Own recomputation only; the reviewer's reference is not here.
        for case in ("A", "B"):
            self.assertTrue(
                self.certs["cases"][case]["cross_check"]
                ["agrees_with_forward_chaining"])


class TestRegenerationIdentity(unittest.TestCase):
    def test_certificates_json_matches_regeneration(self):
        committed = json.loads((A4 / "certificates.json").read_text())
        fresh = generate_a4.generate(generate_a4.load_input())
        strip = lambda c: {k: v for k, v in c.items() if k != "generation"}  # noqa: E731
        self.assertEqual(strip(committed), strip(fresh))

    def test_lean_module_matches_regeneration(self):
        fresh = generate_a4.generate(generate_a4.load_input())
        committed = (REPO / "fm" / "lean" / "AlephIR"
                     / "A4Cases.lean").read_text()
        self.assertEqual(committed, generate_a4.render_lean(fresh))


class TestLeanChecksWhenBuilt(unittest.TestCase):
    def test_a4_case_checks_file(self):
        olean = (REPO / "fm" / "lean" / ".lake" / "build" / "lib" / "lean"
                 / "AlephIR" / "A4Cases.olean")
        lean_home = (Path.home() / ".elan" / "toolchains"
                     / "leanprover--lean4---v4.35.0" / "bin")
        if not olean.exists() or not (lean_home / "lake").exists():
            self.skipTest("A4Cases not built or Lean 4.35.0 unavailable")
        env = dict(os.environ)
        env["PATH"] = f"{lean_home}{os.pathsep}{env.get('PATH', '')}"
        proc = subprocess.run(
            [str(lean_home / "lake"), "env", "lean",
             str(ROOT / "tests" / "A4CaseChecks.lean")],
            cwd=REPO / "fm" / "lean", env=env,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.assertEqual(proc.returncode, 0, proc.stderr[-1500:])
        self.assertNotIn("sorryAx", proc.stdout)


if __name__ == "__main__":
    unittest.main()
