"""Phase 08 (TARGET 008) acceptance: `aleph-ir audit --project` end to end.

AuthorityEffect: None.

Builds the adversarial Lake package `src/alephir/tests/fixtures/phase08/project`
(in a temporary copy), then runs one command: sync, native export in
environment mode with proofs, census, duplicate clusters, Lean replay of the
top clusters through `verify_replay`, the scoped trim candidates (clean rebuild) and the dossier.
Checks the four TARGET 008 counterexamples: (a) hidden transitive
`native_decide`, (b) a `@[simp]` duplicate used by `simp` in another file (and one made
`@[simp]` only by a later file),
(c) a universe-specialized false duplicate, (d) a genuine duplicate theorem.
Needs `lean`/`lake` 4.35 on PATH, a built `aleph-ir` and `aleph-export-ir`.
"""
from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

from aleph_ir.infrastructure.engine_client import EngineClientError, locate_engine_binary
from aleph_ir.infrastructure.export_ir_exe import ExporterUnavailable, locate_native_exporter

LAKE = shutil.which("lake")
REPO = Path(__file__).resolve().parents[3]
FIXTURE = REPO / "src" / "alephir" / "tests" / "fixtures" / "phase08" / "project"


def _tool(fn, exc):
    try:
        return fn()
    except exc:
        return None


@unittest.skipUnless(LAKE, "requires lake (Lean 4.35) on PATH")
class TestPhase08AuditLive(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        engine = _tool(locate_engine_binary, EngineClientError)
        exporter = _tool(locate_native_exporter, ExporterUnavailable)
        if engine is None or exporter is None:
            raise unittest.SkipTest("aleph-ir or aleph-export-ir not built")
        cls.td = tempfile.TemporaryDirectory()
        work = Path(cls.td.name)
        proj = work / "project"
        shutil.copytree(FIXTURE, proj, ignore=shutil.ignore_patterns(".lake"))
        subprocess.run([LAKE, "build"], cwd=proj, check=True, capture_output=True)
        # The export-pool input fence (Phase 05) fails any job whose inputs were
        # written within RACY_WINDOW_NS (2 s) of its start; a fresh build must age
        # first, or the run is refused `artifact-changed-during-export` (found in
        # ALEPHIR_REFACTOR_010: this test was timing-dependent).
        time.sleep(2.5)
        cls.out = work / "dossier"
        res = subprocess.run(
            [str(engine), "audit", "--out", str(cls.out), "--project", str(proj),
             "--olean-root", str(proj / ".lake" / "build" / "lib" / "lean"),
             "--exporter", str(exporter), "--verify-top", "50", "--jobs", "2"],
            check=False, capture_output=True, text=True)
        if res.returncode != 0:
            raise AssertionError(res.stdout + res.stderr)
        cls.summary = json.loads(res.stdout)
        cls.d = json.loads((cls.out / "audit.json").read_text(encoding="utf-8"))

    @classmethod
    def tearDownClass(cls) -> None:
        cls.td.cleanup()

    def removable(self) -> dict:
        return {c["name"]: c for c in self.d["trim"]["removable_duplicates"]}

    def verdict(self, left: str, right: str) -> dict:
        for c in self.d["clusters"]:
            for v in c["verdicts"]:
                if v["left"] == left and v["right"] == right:
                    return v
        raise AssertionError(f"no verdict {left} {right}")

    def test_whole_project_and_replay_ran(self) -> None:
        self.assertEqual(self.summary["outcome"], "accepted")
        self.assertTrue(self.d["corpus_whole"], self.d["corpus_whole_detail"])
        self.assertEqual(self.d["replay"]["status"], "ran")
        self.assertEqual(self.d["trim"]["status"], "rebuild-verified-scoped", self.d["trim"])
        self.assertEqual(self.d["trim"]["rebuild"]["exit"], 0)

    def test_a_every_taint_found_with_witness(self) -> None:
        flagged = {e["name"]: e for e in self.d["axiom_census"]["flagged"]}
        self.assertEqual(set(flagged), {"nd0", "nd1", "nd2", "nd3", "nd4", "ndTop",
                                        "s0", "s1", "myAx", "usesMyAx"})
        top = flagged["ndTop"]
        self.assertEqual(top["categories"], ["native-decide"])
        self.assertEqual(top["witnesses"][0]["path"], ["ndTop", "nd4", "nd3", "nd2", "nd1", "nd0"])
        self.assertEqual(flagged["s1"]["categories"], ["sorry"])
        # a tainted duplicate is never promoted
        self.assertFalse(self.verdict("s0clean", "s0")["promoted"])

    def test_b_simp_duplicates(self) -> None:
        rem = self.removable()
        self.assertNotIn("double_eq", rem)   # @[simp], used by simp in Use.lean
        self.assertNotIn("triple_eq", rem)   # @[simp], no user in the corpus
        self.assertEqual(rem["double_eq'"]["kept_duplicate"], "double_eq")
        self.assertEqual(rem["triple_eq'"]["kept_duplicate"], "triple_eq")
        self.assertNotIn("instInhabitedWrap", rem)
        self.assertNotIn("Wrap.toNat", rem)  # @[coe]
        # @[simp] added in Use.lean, after the module that declares it: seen only in the
        # final environment, so quad_eq' is kept.
        self.assertNotIn("quad_eq'", rem)
        changed = {c["name"]: c for c in self.d["attribute_environment"]["changed_from_per_module_export"]}
        self.assertEqual(changed["quad_eq'"]["final_environment"], ["simp"])
        self.assertTrue(self.d["attribute_environment"]["final"])

    def test_c_universe_specialized_false_duplicate(self) -> None:
        members = {m for c in self.d["clusters"] for m in c["members"]}
        self.assertNotIn("idEq", members)
        self.assertNotIn("idEqType", members)
        # swapped universe parameters: one statement cluster, not promoted by rfl
        self.assertFalse(self.verdict("pairEq", "pairEq'")["promoted"])
        self.assertNotIn("pairEq'", self.removable())

    def test_d_genuine_duplicate_verified_and_removable(self) -> None:
        v = self.verdict("add_zero_eq", "add_zero_eq'")
        self.assertTrue(v["promoted"])
        self.assertEqual(v["class"], "kernel-definitional")
        rem = self.removable()["add_zero_eq'"]
        self.assertEqual(rem["kept_duplicate"], "add_zero_eq")
        self.assertEqual(rem["reverse_dependents_in_corpus"], 0)
        rows = json.loads((self.out / "replay" / "rows.json").read_text(encoding="utf-8"))
        self.assertEqual(rows[rem["replay_row_index"]]["right"], "add_zero_eq'")

    def test_reference_from_private_declaration_is_seen(self) -> None:
        # add_zero_eq'' is used only by a private theorem, which the default
        # export leaves out; the final-environment pass finds the reference.
        self.assertTrue(self.verdict("add_zero_eq", "add_zero_eq''")["promoted"])
        self.assertNotIn("add_zero_eq''", self.removable())
        hidden = {h["name"]: h["referenced_by"] for h in
                  self.d["attribute_environment"]["references_outside_default_export"]}
        self.assertEqual(hidden["add_zero_eq''"], ["_private.AuditFix.Use.0.privUse"])

    def test_same_type_definitions_are_not_duplicates(self) -> None:
        self.assertFalse(self.verdict("double", "f1")["promoted"])
        self.assertNotIn("f1", self.removable())

    def test_receipt_binds_every_file(self) -> None:
        receipt = json.loads((self.out / "receipt.json").read_text(encoding="utf-8"))
        for name, sha in receipt["files"].items():
            self.assertEqual(hashlib.sha256((self.out / name).read_bytes()).hexdigest(), sha, name)
        for f in receipt["inputs"]:
            self.assertEqual(hashlib.sha256(Path(f["path"]).read_bytes()).hexdigest(), f["sha256"])


if __name__ == "__main__":
    unittest.main()
