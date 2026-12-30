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
import sqlite3
import tempfile
from unittest.mock import patch
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
A4 = ROOT / "a4"
REPO = ROOT.parents[1]
sys.path.insert(0, str(A4))

import generate_a4  # noqa: E402
import run_a4  # noqa: E402
from aleph_ir.infrastructure import executables  # noqa: E402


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


class TestReplay(unittest.TestCase):
    def test_arm_isolation(self):
        certs = generate_a4.generate(generate_a4.load_input())
        for arm in ("wdp", "aleph"):
            source = run_a4.arm_file(arm, run_a4.ARM_CASES["A"][arm], certs)
            self.assertNotIn("import AlephIR.A4Cases", source)
            if arm == "wdp":
                self.assertNotIn("AlephIR", source)

    def test_budget(self):
        m = dict(exit_code=0, wall_seconds=900, peak_child_rss_kb=4194304)
        self.assertEqual(run_a4.score(m, "proof"), "accepted proof")
        for change in (dict(exit_code=124), dict(wall_seconds=901),
                       dict(peak_child_rss_kb=4194305)):
            self.assertEqual(run_a4.score(m | change, "proof"), "timeout")
        self.assertEqual(run_a4.score(m | dict(exit_code=1), "proof"), "refusal")

    def test_axiom_audit(self):
        lines = [f"'{name}' depends on axioms: [propext]"
                 for name in [*run_a4.a3.REQUIRED_EDGES, *run_a4.CASE_DECLS]]
        run_a4.validate_audit(lines)
        for bad in ([], lines[:-1], lines + lines[:1],
                    [lines[0].replace("propext", "sorryAx"), *lines[1:]]):
            with self.assertRaises(run_a4.a3.PipelineError):
                run_a4.validate_audit(bad)

    def test_wrong_bridge_owner(self):
        def engine(_, args):
            name = args[args.index("--name") + 1]
            if args[0] == "query":
                return [dict(name=name, package=run_a4.a3.PACKAGE,
                             module="AlephIR.A4Cases", kind="theorem",
                             checked_toolchain="4.35.0")]
            target, = run_a4.CASE_EDGES[name]
            node = f"decl:{run_a4.a3.PACKAGE}@4.35.0::Wrong::{target}#1"
            return dict(index_coverage_complete=True, nodes=[node])
        with patch.object(run_a4.a3, "engine", engine):
            with self.assertRaises(run_a4.a3.DependencyError):
                run_a4.check_case_edges(Path("bin"), Path("db"), "4.35.0")

    def test_engine_failure_cannot_pass_negative_control(self):
        with tempfile.TemporaryDirectory() as directory:
            db = Path(directory) / "index.sqlite"
            conn = sqlite3.connect(db)
            conn.executescript("""
                CREATE TABLE declaration(id, name);
                CREATE TABLE decl_dep(decl_id, target_name);
                INSERT INTO declaration VALUES(1, 'AlephIR.A4Cases.caseA_derivable');
                INSERT INTO decl_dep VALUES(1, 'AlephIR.WdpReasoning.proof_sound');
            """)
            conn.close()
            err = run_a4.a3.PipelineError("engine unavailable")
            with patch.object(run_a4, "check_case_edges", side_effect=err):
                with self.assertRaisesRegex(run_a4.a3.PipelineError, "unavailable"):
                    run_a4.negative_control(Path("bin"), db, "4.35.0", db.parent)


class TestLeanChecksWhenBuilt(unittest.TestCase):
    def test_a4_case_checks_file(self):
        olean = (REPO / "fm" / "lean" / ".lake" / "build" / "lib" / "lean"
                 / "AlephIR" / "A4Cases.olean")
        try:
            lean_home = run_a4.a3.lean_bindir()
        except run_a4.a3.PipelineError:
            self.skipTest("Lean unavailable")
        lake = executables.tool_path(lean_home, "lake")
        if not olean.exists() or not lake.exists():
            self.skipTest("A4Cases not built or Lean 4.35.0 unavailable")
        env = dict(os.environ)
        env["PATH"] = f"{lean_home}{os.pathsep}{env.get('PATH', '')}"
        proc = subprocess.run(
            [str(lake), "env", "lean",
             str(ROOT / "tests" / "A4CaseChecks.lean")],
            cwd=REPO / "fm" / "lean", env=env,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.assertEqual(proc.returncode, 0, proc.stderr[-1500:])
        self.assertNotIn("sorryAx", proc.stdout)


if __name__ == "__main__":
    unittest.main()
