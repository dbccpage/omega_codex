"""Evaluation + adversarial tests (MUSE-IR-001 slice 5). AuthorityEffect: None.

Self-contained: imports only this slice's ``aleph_ir.evaluate`` /
``aleph_ir.schemas``.  Lean/IR checks compile the fixtures under
``tests/fixtures/`` with Lean 4.35.0 (toolchain-upgraded label; pilot
evidence was recorded under 4.33.0) and extract trees with the *shipped*
``fm/lean/AlephIR/ExportIR.lean`` (MUSE-IR-002 slice D: previously these tests used
an external pilot ``Export.lean`` copy, so the shipped exporter was
never exercised here; ``$ALEPH_EXPORT_LEAN`` may still override the
exporter path, and its output is canonicalized through
``aleph_ir.schemas`` either way).  If Lean or the exporter is
unavailable those tests skip with a stated reason; the pure-Python
harness tests still run.

Run:  python3 -m unittest tests.test_evaluate_adversarial -v
  or: python3 tests/test_evaluate_adversarial.py
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REPO_ROOT = ROOT.parent.parent  # omega_engine/alephir -> repo (was off by one: 11 tests skipped)
FIXTURES = HERE / "fixtures"
LEAN_FIXTURES = REPO_ROOT / "fm" / "lean" / "AlephIR" / "Fixtures"
sys.path.insert(0, str(ROOT))

from aleph_ir.domain import schemas
from aleph_ir.domain.evaluate_records import Decl, Edge  # noqa: E402
from aleph_ir.domain.evaluate_scoring import evaluate
from aleph_ir.domain.evaluate_methods import law_roles, method_lean_replay, name_similarity
from aleph_ir.domain.evaluate_synthetic import synthetic_corpus

SHIPPED_EXPORT_IR = REPO_ROOT / "fm" / "lean" / "AlephIR" / "ExportIR.lean"

PINNED_LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"


def find_lean() -> str | None:
    env = os.environ.get("LEAN_BIN")
    if env and Path(env).exists():
        return env
    if PINNED_LEAN.exists():
        return str(PINNED_LEAN)
    return shutil.which("lean")


def find_export() -> Path | None:
    """The shipped exporter by default; env override only if explicit."""
    override = os.environ.get("ALEPH_EXPORT_LEAN")
    if override:
        return Path(override) if Path(override).exists() else None
    return SHIPPED_EXPORT_IR if SHIPPED_EXPORT_IR.exists() else None


def contains_nat(tree, n: int) -> bool:
    if isinstance(tree, list):
        if tree[:1] == ["nat"] and len(tree) == 2 and tree[1] == n:
            return True
        return any(contains_nat(t, n) for t in tree)
    return False


class TestEvaluateHarness(unittest.TestCase):
    def test_synthetic_metrics_exact(self):
        decls, gt, ver = synthetic_corpus(seed=0)
        rep = evaluate(decls, gt, ver, clock=time.perf_counter)
        self.assertEqual(rep["decls"], 21)
        self.assertEqual(rep["eligible_defs"], 16)  # match_1 helper excluded
        self.assertEqual(rep["positive_bridges"], 7)
        self.assertEqual(rep["eligible_coverage"], 1.0)
        m = rep["methods"]
        # Name search finds 6/7, misses Recoverable, false-promotes rank/rank.
        self.assertEqual(m["name-search"]["verified_hits_first10"], 6)
        self.assertEqual(m["name-search"]["missed_known_bridges"], 1)
        self.assertEqual(m["name-search"]["false_promotions"], 1)
        # Body-tree matching misses wrapper/renamed bodies (pilot: 7 of 12).
        self.assertEqual(m["normalized-tree"]["verified_hits_first10"], 2)
        self.assertEqual(m["normalized-tree"]["missed_known_bridges"], 5)
        self.assertEqual(m["normalized-tree"]["false_promotions"], 0)
        # Typed-law join recovers the two law-bearing bridges only.
        self.assertEqual(m["typed-law"]["verified_hits_first10"], 2)
        self.assertEqual(m["typed-law"]["false_promotions"], 0)
        # Replay lists every verified bridge; the 4.33.0-stamped one is
        # flagged, not promoted (promoted_total 6 of 7 positives).
        self.assertEqual(m["lean-replay"]["verified_hits_first10"], 7)
        self.assertEqual(m["lean-replay"]["missed_known_bridges"], 0)
        self.assertEqual(m["lean-replay"]["promoted_total"], 6)
        self.assertEqual(m["lean-replay"]["flags"],
                         {"toolchain_mismatch_not_promoted": 1})
        for method in m.values():
            self.assertGreater(method["storage_bytes"], 0)
            self.assertGreaterEqual(method["wall_s"], 0.0)
        # Without an injected clock the domain measures nothing.
        self.assertTrue(all(v["wall_s"] is None
                            for v in evaluate(decls, gt, ver)["methods"].values()))

    def test_deterministic_counts(self):
        a = evaluate(*synthetic_corpus(seed=3))
        b = evaluate(*synthetic_corpus(seed=3))
        for name in a["methods"]:
            for key, val in a["methods"][name].items():
                if key != "wall_s":
                    self.assertEqual(val, b["methods"][name][key], f"{name}.{key}")

    def test_toolchain_mismatch_flagged_not_promoted(self):
        record = json.loads((FIXTURES / "toolchain_mismatch.record.json").read_text())
        self.assertEqual(record["toolchain"], "4.33.0")
        self.assertEqual(record["expected_toolchain"], "4.35.0")
        decls = [Decl("x", record["left"], "def", 0, None, None, "Aleph"),
                 Decl("y", record["right"], "def", 0, None, None, "Math")]
        edge = Edge(record["left"], record["right"], record["evidence"],
                    record["toolchain"])
        res = method_lean_replay(decls, [decls[0]], verification=[edge],
                                 expected_toolchain=record["expected_toolchain"])
        self.assertEqual(res.candidates[record["left"]], [record["right"]])
        self.assertEqual(res.promoted, set())  # distinct evidence, recheck first
        self.assertEqual(res.flags["toolchain_mismatch_not_promoted"], 1)
        # Same record rechecked under the current toolchain does promote.
        fresh = Edge(edge.left, edge.right, edge.evidence, "4.35.0")
        res2 = method_lean_replay(decls, [decls[0]], verification=[fresh],
                                  expected_toolchain="4.35.0")
        self.assertEqual(res2.promoted, {(edge.left, edge.right)})

    def test_same_name_similarity_is_one(self):
        self.assertEqual(name_similarity("Adv.SameName.Left.rank",
                                         "Adv.SameName.Right.rank"), 1.0)


class TestAdversarialLean(unittest.TestCase):
    """Compile fixtures (4.35.0) and assert detector/verifier behaviour on IR."""

    @classmethod
    def setUpClass(cls):
        cls.lean = find_lean()
        if not cls.lean:
            raise unittest.SkipTest("no Lean toolchain found (LEAN_BIN/pinned/PATH)")
        version = subprocess.run([cls.lean, "--version"], capture_output=True,
                                 text=True, timeout=60).stdout
        cls.version = version.strip()
        if str(PINNED_LEAN) == cls.lean and "4.35.0" not in version:
            raise unittest.SkipTest(f"pinned lean is not 4.35.0: {version}")
        scratch_parent = Path.home() / "workspace/aleph_ir/work/evaluation"
        parent = str(scratch_parent) if scratch_parent.is_dir() else None
        cls.tmp = Path(tempfile.mkdtemp(prefix="adv-fixtures-", dir=parent))
        cls.lean_files = sorted(LEAN_FIXTURES.glob("*.lean"))
        cls.compile_results = {}
        oleans = []
        for src in cls.lean_files:
            shutil.copy(src, cls.tmp / src.name)
            proc = subprocess.run(
                [cls.lean, "-o", src.stem + ".olean", src.name],
                cwd=cls.tmp, capture_output=True, text=True, timeout=300)
            cls.compile_results[src.name] = proc
            if proc.returncode == 0:
                oleans.append(src.stem + ".olean")
        cls.ir = {}
        export = find_export()
        cls.export_found = export is not None
        cls.export_path = export
        if export is not None and oleans:
            shutil.copy(export, cls.tmp / "ExportIR.lean")
            proc = subprocess.run([cls.lean, "--run", "ExportIR.lean", *oleans],
                                  cwd=cls.tmp, capture_output=True, text=True,
                                  timeout=600)
            cls.export_proc = proc
            for line in proc.stdout.splitlines():
                if line.strip():
                    # Canonicalize through the shared schema: shipped
                    # ExportIR dict rows (source_file/level_params/...)
                    # and pilot list rows both land here unchanged in
                    # meaning, with universe count = len(level_params).
                    r = schemas.normalize_declaration_row(json.loads(line))
                    cls.ir[r["name"]] = {
                        "file": r["source_file"], "kind": r["kind"],
                        "universes": r["universe_count"],
                        "level_params": r["level_params"],
                        "module": r["module"], "corpus": r["corpus"],
                        "schema_version": r["schema_version"],
                        "type": r["type_tree"], "body": r["body_tree"]}

    @classmethod
    def tearDownClass(cls):
        if hasattr(cls, "tmp"):
            shutil.rmtree(cls.tmp, ignore_errors=True)

    def row(self, name):
        if not self.export_found:
            self.skipTest("shipped fm/lean/AlephIR/ExportIR.lean not found; IR checks skipped")
        self.assertIn(name, self.ir, f"{name} missing from exported IR")
        return self.ir[name]

    def test_all_fixtures_compile(self):
        self.assertEqual(len(self.lean_files), 9)
        for name, proc in self.compile_results.items():
            self.assertEqual(proc.returncode, 0,
                             f"{name} failed under {self.version}:\n{proc.stderr}")

    def test_export_ran(self):
        if not self.export_found:
            self.skipTest("shipped fm/lean/AlephIR/ExportIR.lean not found")
        self.assertEqual(self.export_proc.returncode, 0, self.export_proc.stderr)
        self.assertGreaterEqual(len(self.ir), 40)
        if not os.environ.get("ALEPH_EXPORT_LEAN"):
            # The shipped exporter, not an external pilot copy.
            self.assertEqual(self.export_path, SHIPPED_EXPORT_IR)
            for name, r in self.ir.items():
                # export-ir-v2 since ALEPHIR_REFACTOR_002
                self.assertEqual(r["schema_version"], 2, name)
                self.assertTrue(r["file"].endswith(".olean"), (name, r["file"]))
                self.assertEqual(r["universes"], len(r["level_params"]), name)

    def test_changed_hypothesis_not_same_law(self):
        plain = self.row("Adv.ChangedHypothesis.classifies")
        guarded = self.row("Adv.ChangedHypothesis.classifies_guarded")
        # Same conclusion shape: a conclusion-only join proposes both.
        self.assertIn(("classifier", "Adv.ChangedHypothesis.op"),
                      law_roles(plain["type"]))
        self.assertIn(("classifier", "Adv.ChangedHypothesis.op"),
                      law_roles(guarded["type"]))
        # But telescopes differ (extra guard), so they are not the same law.
        self.assertNotEqual(plain["type"], guarded["type"])
        self.assertNotEqual(self.row("Adv.ChangedHypothesis.LawPlain")["type"],
                            self.row("Adv.ChangedHypothesis.LawGuarded")["type"])

    def test_reversed_implication_not_classifier(self):
        fwd = self.row("Adv.ReversedImplication.fwd")
        self.assertEqual(law_roles(fwd["type"]), [])  # implication, not iff
        self.assertIn("Adv.ReversedImplication.not_classifier", self.ir)

    def test_reordered_arguments(self):
        ab = self.row("Adv.ReorderedArguments.subAB")
        ba = self.row("Adv.ReorderedArguments.subBA")
        self.assertEqual(ab["type"], ba["type"])       # same type skeleton
        self.assertNotEqual(ab["body"], ba["body"])    # different meaning
        self.assertIn("Adv.ReorderedArguments.separated", self.ir)

    def test_universe_difference(self):
        box0 = self.row("Adv.UniverseDifference.Box0")
        box1 = self.row("Adv.UniverseDifference.Box1")
        self.assertNotEqual(box0["type"], box1["type"])  # Sort level differs
        idu = self.row("Adv.UniverseDifference.IdU")
        idv = self.row("Adv.UniverseDifference.IdV")
        self.assertEqual(idu["universes"], 1)
        self.assertEqual(idv["universes"], 1)
        # Parameter names erased/numbered: trees agree, so the universe
        # mapping must be carried on the edge, not read off the tree.
        self.assertEqual(idu["type"], idv["type"])
        self.assertEqual(idu["body"], idv["body"])

    def test_empty_domain_separation(self):
        fib = self.row("Adv.EmptyDomain.FiberConstant")
        fac = self.row("Adv.EmptyDomain.Factors")
        self.assertEqual(fib["type"], fac["type"])     # identical types
        self.assertNotEqual(fib["body"], fac["body"])
        # Separating instance compiled: promotion must be refused.
        self.assertIn("Adv.EmptyDomain.separated", self.ir)
        self.assertIn("Adv.EmptyDomain.defs_not_equal", self.ir)

    def test_altered_literal(self):
        seven = self.row("Adv.AlteredLiteral.seven")
        eight = self.row("Adv.AlteredLiteral.eight")
        self.assertEqual(seven["type"], eight["type"])
        self.assertNotEqual(seven["body"], eight["body"])
        self.assertTrue(contains_nat(seven["body"], 7))
        self.assertTrue(contains_nat(eight["body"], 8))
        self.assertNotEqual(self.row("Adv.AlteredLiteral.cap7")["body"],
                            self.row("Adv.AlteredLiteral.cap8")["body"])

    def test_toolchain_mismatch_fixture(self):
        left = self.row("Adv.ToolchainMismatch.leftDef")
        right = self.row("Adv.ToolchainMismatch.rightDef")
        # Under 4.35.0 the pair is tree-identical and bridge compiles; the
        # 4.33.0 record is still distinct evidence (see harness test).
        self.assertEqual(left["type"], right["type"])
        self.assertEqual(left["body"], right["body"])
        self.assertIn("Adv.ToolchainMismatch.bridge", self.ir)
        actual_version = subprocess.check_output(
            [self.lean, "--version"], text=True).strip().splitlines()[0]
        self.assertEqual(self.version, actual_version)

    def test_wrapper_obscured_equality(self):
        fibre = self.row("Adv.WrapperObscured.FibreConstant")
        const = self.row("Adv.WrapperObscured.ConstantOnFibers")
        plain = self.row("Adv.WrapperObscured.FiberConstant")
        self.assertEqual(fibre["type"], const["type"])
        self.assertNotEqual(fibre["body"], const["body"])  # wrapper obscures
        self.assertEqual(plain["body"], const["body"])     # same-body pair
        # rfl theorems compiled: body mismatch is not a separation.
        self.assertIn("Adv.WrapperObscured.wrapper_rfl", self.ir)

    def test_same_name_different_meaning(self):
        left = self.row("Adv.SameName.Left.rank")
        right = self.row("Adv.SameName.Right.rank")
        self.assertEqual(name_similarity("Adv.SameName.Left.rank",
                                         "Adv.SameName.Right.rank"), 1.0)
        self.assertEqual(left["type"], right["type"])
        self.assertNotEqual(left["body"], right["body"])
        self.assertIn("Adv.SameName.separated", self.ir)


if __name__ == "__main__":
    unittest.main(verbosity=2)
