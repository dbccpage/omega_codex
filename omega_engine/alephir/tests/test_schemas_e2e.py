"""Shared-schema + end-to-end integration tests (MUSE-IR-002 slice D).

AuthorityEffect: None.

Covers the P1 schema-unification findings:
  * ExportIR rows (source_file/level_params/type_tree/body_tree) fed to
    ``evaluate.load_ir`` keep source identity, universe count, corpus
    (previously: file="", universes=0, corpus="Math" for everything);
  * verifier output (JSON array, class/relation, kernel-definitional /
    proved-logical-iff, full toolchain string + label) fed to
    ``evaluate.load_edges`` maps to RFL/IFF with normalized toolchain
    (previously: crash on the array, or UNRESOLVED + toolchain mismatch);
  * end-to-end: Lean source -> lean -o -> shipped ExportIR -> index
    ingest -> detect candidates -> verify (rfl/iff/separating) ->
    checked_edge persist -> evaluate, with NO manual schema conversion
    anywhere in the test (producer files are handed to consumers as-is);
  * regression harness strict mode: absent pilot evidence exits nonzero
    under --strict / ALEPH_REGRESSION_STRICT, skips to success without;
    reproduced TSVs are compared as raw bytes, not parsed rows.

Run:  python3 -m unittest tests.test_schemas_e2e -v
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

from aleph_ir.domain import schemas
from aleph_ir.domain.evaluate_scoring import evaluate  # noqa: E402
from aleph_ir.infrastructure.corpus_files import load_edges, load_ir

PINNED_LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
EXPORT_IR = ROOT.parent.parent / "fm" / "lean" / "AlephIR" / "ExportIR.lean"
FULL_TOOLCHAIN = ("Lean (version 4.35.0, x86_64-unknown-linux-gnu, "
                  "commit 9a1e2b3, Release) [toolchain-upgraded]")


def find_lean() -> str | None:
    env = os.environ.get("LEAN_BIN")
    if env and Path(env).exists():
        return env
    if PINNED_LEAN.exists():
        return str(PINNED_LEAN)
    return shutil.which("lean")


class TestSchemas(unittest.TestCase):
    def test_exportir_row_keeps_identity_universes_corpus(self):
        row = {"schema_version": 1, "module": "Aleph.Foo",
               "source_file": "out/Aleph/Foo.olean", "name": "Aleph.f",
               "kind": "def", "level_params": ["u", "v"],
               "type_tree": ["sort", ["0"]], "body_tree": ["nat", 1]}
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "decl.jsonl"
            p.write_text(json.dumps(row) + "\n")
            (decl,) = load_ir(p)
        self.assertEqual(decl.file, "out/Aleph/Foo.olean")
        self.assertEqual(decl.universes, 2)
        self.assertEqual(decl.level_params, ("u", "v"))
        self.assertEqual(decl.corpus, "Aleph")
        self.assertEqual(decl.module, "Aleph.Foo")
        self.assertEqual(decl.schema_version, 1)

    def test_pilot_and_dict_rows_still_load(self):
        rows = [["out/Aleph/Foo.olean", "Aleph.f", "def", 1,
                 ["sort", ["u", 0]], ["nat", 1]],
                ["out/Math/Bar.olean", "Math.g", "def", 0, None, None],
                {"file": "x/Baz.olean", "name": "Baz.h", "kind": "def",
                 "universes": 3, "type": None, "body": None}]
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "decl.jsonl"
            p.write_text("".join(json.dumps(r) + "\n" for r in rows))
            decls = load_ir(p)
        self.assertEqual([(d.corpus, d.universes) for d in decls],
                         [("Aleph", 1), ("Math", 0), ("Baz", 3)])

    def test_corpus_generic_is_not_silently_math(self):
        self.assertEqual(schemas.corpus_of("Foo.olean", "Foo", "Foo.bar"),
                         "Foo")
        self.assertEqual(schemas.corpus_of("", "", "Aleph.bar"), "Aleph")
        self.assertEqual(schemas.corpus_of("", "", "Math.bar"), "Math")
        self.assertEqual(schemas.corpus_of("out/ReportFiberDescent.olean"),
                         "Math")  # pilot layout, non-Aleph side
        self.assertEqual(schemas.corpus_of("x.olean", explicit="Custom"),
                         "Custom")

    def test_verifier_array_maps_classes_and_toolchain(self):
        rows = [
            {"left": "A.f", "right": "B.g", "class": "kernel-definitional",
             "relation": "kernel-definitional", "toolchain": FULL_TOOLCHAIN},
            {"left": "A.h", "right": "B.i", "class": "exact-structural",
             "toolchain": FULL_TOOLCHAIN},
            {"left": "A.j", "right": "B.k", "class": "proved-logical-iff",
             "toolchain": FULL_TOOLCHAIN},
            {"left": "A.l", "right": "B.m",
             "class": "verified-separating-counterexample",
             "toolchain": FULL_TOOLCHAIN},
            {"left": "A.n", "right": "B.o", "class": "conditional",
             "toolchain": FULL_TOOLCHAIN},
            {"left": "A.p", "right": "B.q", "class": "proved-propositional",
             "toolchain": FULL_TOOLCHAIN},
            {"left": "A.r", "right": "B.s", "class": "unresolved",
             "toolchain": FULL_TOOLCHAIN},
            {"left": "A.t", "right": "B.u",
             "class": "kernel-checked-statement",
             "toolchain": FULL_TOOLCHAIN},
        ]
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "checked_edges.json"  # verifier writes an array
            p.write_text(json.dumps(rows, indent=2))
            edges = load_edges(p)
        self.assertEqual([e.evidence for e in edges],
                         ["RFL", "RFL", "IFF", "SEPARATED",
                          "UNRESOLVED", "UNRESOLVED", "UNRESOLVED",
                          "UNRESOLVED"])
        self.assertTrue(all(e.toolchain == "4.35.0" for e in edges))
        self.assertEqual(edges[0].fine_class, "kernel-definitional")
        self.assertEqual(edges[2].fine_class, "proved-logical-iff")

    def test_new_verifier_fields_also_consumed(self):
        # Rows carrying the canonical fields verify.py now emits.
        row = {"schema_version": 1, "evidence": "RFL",
               "toolchain_version": "4.35.0", "left": "A.f", "right": "B.g",
               "class": "kernel-definitional", "toolchain": FULL_TOOLCHAIN}
        edge = schemas.normalize_evidence_row(row)
        self.assertEqual(edge["evidence"], "RFL")
        self.assertEqual(edge["toolchain"], "4.35.0")
        self.assertEqual(edge["toolchain_raw"], FULL_TOOLCHAIN)

    def test_toolchain_normalization(self):
        self.assertEqual(schemas.normalize_toolchain("4.35.0"), "4.35.0")
        self.assertEqual(schemas.normalize_toolchain(FULL_TOOLCHAIN), "4.35.0")
        self.assertEqual(schemas.normalize_toolchain("leanprover/lean4:v4.33.0"),
                         "4.33.0")
        self.assertIsNone(schemas.normalize_toolchain(None))
        self.assertIsNone(schemas.normalize_toolchain(""))
        self.assertIsNone(schemas.normalize_toolchain("toolchain-upgraded"))
        self.assertTrue(schemas.toolchain_matches(FULL_TOOLCHAIN, "4.35.0"))
        self.assertFalse(schemas.toolchain_matches(FULL_TOOLCHAIN, "4.33.0"))
        self.assertFalse(schemas.toolchain_matches(None, "4.35.0"))

    def test_parse_rows_text_formats(self):
        self.assertEqual(schemas.parse_rows_text('[{"a": 1}]'), [{"a": 1}])
        self.assertEqual(schemas.parse_rows_text('{"a": 1}\n{"a": 2}\n'),
                         [{"a": 1}, {"a": 2}])
        self.assertEqual(
            schemas.parse_rows_text('["f","n","def",0,null,null]\n'
                                    '["g","m","def",1,null,null]\n'),
            [["f", "n", "def", 0, None, None], ["g", "m", "def", 1, None, None]])
        self.assertEqual(schemas.parse_rows_text("a\tb\n1\t2\n"),
                         [{"a": "1", "b": "2"}])
        self.assertEqual(schemas.parse_rows_text(""), [])


ALEPH_SRC = """\
namespace Aleph
def FiberConstant {X Y Z : Type} (r : X → Y) (d : X → Z) : Prop :=
  ∀ x₁ x₂, r x₁ = r x₂ → d x₁ = d x₂
def FibreConstant {X Y Z : Type} (r : X → Y) (d : X → Z) : Prop :=
  FiberConstant r d
def IdU.{u} (α : Type u) : Type u := α
def Rank (n : Nat) : Prop := n = 7
def EvenNat (n : Nat) : Prop := ∃ k, n = 2 * k
end Aleph
"""

MATH_SRC = """\
namespace Math
def ConstantOnFibers {X Y Z : Type} (r : X → Y) (d : X → Z) : Prop :=
  ∀ x₁ x₂, r x₁ = r x₂ → d x₁ = d x₂
def IdV.{v} (α : Type v) : Type v := α
def Rank (n : Nat) : Prop := n = 8
def EvenNat' (n : Nat) : Prop := ∃ k, n = k + k
end Math
"""


class TestEndToEnd(unittest.TestCase):
    """Lean source -> compile -> ExportIR -> index -> detect -> verify
    -> checked_edge -> evaluate, producer files handed over as-is."""

    @classmethod
    def setUpClass(cls):
        cls.lean = find_lean()
        if not cls.lean:
            raise unittest.SkipTest("no Lean toolchain found")
        if not EXPORT_IR.exists():
            raise unittest.SkipTest("shipped fm/lean/AlephIR/ExportIR.lean not found")
        cls.tmp = Path(tempfile.mkdtemp(prefix="aleph-ir-e2e-"))
        for stem, src in (("AlephSide", ALEPH_SRC), ("MathSide", MATH_SRC)):
            (cls.tmp / f"{stem}.lean").write_text(src)
            proc = subprocess.run(
                [cls.lean, "-o", f"{stem}.olean", f"{stem}.lean"],
                cwd=cls.tmp, capture_output=True, text=True, timeout=300)
            if proc.returncode != 0:
                raise AssertionError(f"{stem} compile failed:\n{proc.stdout}")
        proc = subprocess.run(
            [cls.lean, "--run", str(EXPORT_IR),
             "AlephSide.olean", "MathSide.olean"],
            cwd=cls.tmp, capture_output=True, text=True, timeout=300)
        if proc.returncode != 0:
            raise AssertionError(f"ExportIR failed:\n{proc.stdout}{proc.stderr}")
        cls.decl_jsonl = cls.tmp / "decl.jsonl"
        cls.decl_jsonl.write_text(proc.stdout)

    @classmethod
    def tearDownClass(cls):
        if hasattr(cls, "tmp"):
            shutil.rmtree(cls.tmp, ignore_errors=True)

    def test_end_to_end(self):
        from aleph_ir.domain.detect_pairs import bucket_pairs
        from aleph_ir.domain.detect_records import load_records
        from aleph_ir.infrastructure.index_evidence import add_checked_edge
        from aleph_ir.infrastructure.index_schema import connect, init_db
        from aleph_ir.infrastructure.index_builds import ingest_records
        from aleph_ir.domain.ir import read_jsonl
        from aleph_ir.infrastructure.verify_common import LeanEnv
        from aleph_ir.infrastructure.verify_replay import verify_pairs

        # --- evaluator loads ExportIR output directly -------------------
        decls = load_ir(self.decl_jsonl)
        by_name = {d.name: d for d in decls}
        self.assertEqual(len(decls), 9)
        wrapper = by_name["Aleph.FibreConstant"]
        self.assertEqual(wrapper.file, "AlephSide.olean")
        self.assertEqual(wrapper.module, "AlephSide")
        self.assertEqual(wrapper.corpus, "Aleph")
        self.assertEqual(wrapper.universes, 0)
        self.assertEqual(by_name["Math.ConstantOnFibers"].corpus, "Math")
        self.assertEqual(by_name["Aleph.IdU"].universes, 1)
        self.assertEqual(by_name["Aleph.IdU"].level_params, ("u",))
        self.assertEqual(by_name["Math.IdV"].universes, 1)
        self.assertEqual(by_name["Math.IdV"].level_params, ("v",))

        # --- index ingest of the same file, unchanged -------------------
        conn = connect(str(self.tmp / "index.db"))
        init_db(conn)
        with open(self.decl_jsonl) as fh:
            stats = ingest_records(conn, read_jsonl(fh))
        self.assertEqual(stats, {"seen": 9, "inserted": 9, "deduped": 0})
        row = conn.execute(
            "SELECT universe_count, level_params_json FROM declaration "
            "WHERE name='Aleph.IdU'").fetchone()
        self.assertEqual(row, (1, '["u"]'))
        decl_id = {name: i for i, name in conn.execute(
            "SELECT id, name FROM declaration")}

        # --- detect candidates from the same file, unchanged -----------
        records = load_records(Path(self.decl_jsonl).read_text().splitlines())
        detected = bucket_pairs(records, mode="cross")["pairs"]
        pairs = {frozenset((p.left.name, p.right.name)): p for p in detected}
        wrapper_key = frozenset(("Aleph.FibreConstant",
                                 "Math.ConstantOnFibers"))
        self.assertIn(wrapper_key, pairs)
        self.assertFalse(pairs[wrapper_key].same_body)  # wrapper obscures
        self.assertTrue(pairs[frozenset(("Aleph.FiberConstant",
                                         "Math.ConstantOnFibers"))].same_body)
        self.assertIn(frozenset(("Aleph.IdU", "Math.IdV")), pairs)
        self.assertIn(frozenset(("Aleph.Rank", "Math.Rank")), pairs)
        self.assertIn(frozenset(("Aleph.EvenNat", "Math.EvenNat'")), pairs)

        # --- verify the detected pairs (rfl / iff / separating) --------
        def cand(left, right, checks=None):
            p = pairs[frozenset((left, right))]
            d = {"left": left, "right": right,
                 "universe_count": p.left.universe_count
                 if p.left.name == left else p.right.universe_count,
                 "same_body": p.same_body}
            if checks:
                d["checks"] = checks
            return d

        candidates = [
            cand("Aleph.FibreConstant", "Math.ConstantOnFibers"),
            cand("Aleph.FiberConstant", "Math.ConstantOnFibers"),
            cand("Aleph.IdU", "Math.IdV"),
            cand("Aleph.EvenNat", "Math.EvenNat'", checks=[{
                "kind": "iff",
                "statement": "∀ n, Aleph.EvenNat n ↔ Math.EvenNat' n",
                "proof_term": "fun n => ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, "
                              "fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩"}]),
            cand("Aleph.Rank", "Math.Rank", checks=[
                {"kind": "rfl"},
                {"kind": "separating",
                 # separating-instance contract shape (slice B):
                 # L args ∧ ¬ R args on identical arguments
                 "statement": "Aleph.Rank 7 ∧ ¬ Math.Rank 7",
                 "proof_term": "⟨rfl, fun h => absurd h "
                              "(show ¬ (7 = 8) by decide)⟩"}]),
        ]
        env = LeanEnv(lean_bin=self.lean,
                      imports=("AlephSide", "MathSide"),
                      lean_path=(str(self.tmp),),
                      workdir=self.tmp / "verify")
        checked_path = self.tmp / "checked_edges.json"
        result = verify_pairs(candidates, env=env, out_path=checked_path)
        classes = {(r["left"], r["right"]): r["class"] for r in result.rows}
        self.assertEqual(classes[("Aleph.FibreConstant",
                                  "Math.ConstantOnFibers")],
                         "kernel-definitional")
        self.assertEqual(classes[("Aleph.FiberConstant",
                                  "Math.ConstantOnFibers")],
                         "exact-structural")
        self.assertEqual(classes[("Aleph.IdU", "Math.IdV")],
                         "exact-structural")
        self.assertEqual(classes[("Aleph.EvenNat", "Math.EvenNat'")],
                         "proved-logical-iff")
        self.assertEqual(classes[("Aleph.Rank", "Math.Rank")],
                         "verified-separating-counterexample")
        for r in result.rows:  # canonical evidence fields on every row
            self.assertEqual(r["schema_version"],
                             schemas.EVIDENCE_SCHEMA_VERSION)
            self.assertEqual(r["evidence"],
                             schemas.CLASS_TO_EVIDENCE[r["class"]])
            actual_line = subprocess.check_output(
                [self.lean, "--version"], text=True).strip().splitlines()[0]
            actual_ver = schemas.normalize_toolchain(actual_line)
            self.assertEqual(r["toolchain_version"], actual_ver)
            self.assertIn(actual_line, r["toolchain"])  # exact compiler identity preserved

        # --- persist checked edges into the index ----------------------
        for r in result.rows:
            add_checked_edge(conn, decl_id[r["left"]], decl_id[r["right"]],
                             r["relation"], theorem_name=r["theorem_name"],
                             environment=r["environment"],
                             axiom_audit=r["axioms"], owner=r["owner"] or "",
                             proposition=r.get("proposition"),
                             contract=r.get("contract"), scope=r.get("scope"),
                             hypotheses=r.get("elaborated_hypotheses"),
                             substitution=r.get("substitution"),
                             proof_artifact=r.get("theorem_name"),
                             env_manifest=r.get("environment_manifest"),
                             environment_kind=r.get("env_fingerprint_kind"))
        edges_db = conn.execute(
            "SELECT relation FROM checked_edge ORDER BY id").fetchall()
        self.assertEqual([e[0] for e in edges_db],
                         ["kernel-definitional", "exact-structural",
                          "exact-structural", "proved-logical-iff",
                          "verified-separating-counterexample"])
        conn.close()

        # --- evaluate: verifier file + ground-truth TSV, as-is ---------
        gt_path = self.tmp / "ground_truth.tsv"
        gt_path.write_text(
            "Aleph\tMath\tevidence\towner\n"
            "Aleph.FibreConstant\tMath.ConstantOnFibers\tRFL\te2e\n"
            "Aleph.FiberConstant\tMath.ConstantOnFibers\tRFL\te2e\n"
            "Aleph.IdU\tMath.IdV\tRFL\te2e\n"
            "Aleph.EvenNat\tMath.EvenNat'\tIFF\te2e\n"
            "Aleph.Rank\tMath.Rank\tSEPARATED\te2e\n")
        gt = load_edges(gt_path)
        verification = load_edges(checked_path)  # JSON array, no conversion
        self.assertEqual([e.evidence for e in verification],
                         ["RFL", "RFL", "RFL", "IFF", "SEPARATED"])
        self.assertTrue(all(e.toolchain == actual_ver for e in verification))

        report = evaluate(decls, gt, verification,
                          expected_toolchain=actual_ver)
        self.assertEqual(report["corpora"], {"Aleph": 5, "Math": 4})
        self.assertEqual(report["eligible_coverage"], 1.0)
        self.assertEqual(report["positive_bridges"], 4)
        self.assertEqual(report["separated"], 1)
        replay = report["methods"]["lean-replay"]
        self.assertEqual(replay["verified_hits_first10"], 4)
        self.assertEqual(replay["missed_known_bridges"], 0)
        self.assertEqual(replay["promoted_total"], 4)  # Rank not promoted
        self.assertEqual(replay["false_promotions"], 0)
        self.assertEqual(replay["flags"], {})
        # Body-tree matching finds same-body + Id, misses the wrapper.
        tree = report["methods"]["normalized-tree"]
        self.assertEqual(tree["verified_hits_first10"], 2)
        self.assertEqual(tree["missed_known_bridges"], 2)


class TestRegressionStrict(unittest.TestCase):
    def run_regression(self, pilot, baseline, *args, extra_env=None):
        env = {**os.environ, "ALEPH_PILOT_DIR": str(pilot),
               "ALEPH_BASELINE_RUN": str(baseline)}
        env.pop("ALEPH_REGRESSION_STRICT", None)
        if extra_env:
            env.update(extra_env)
        return subprocess.run(
            [sys.executable, str(HERE / "run_regression.py"), *args],
            capture_output=True, text=True, timeout=300, env=env)

    def test_strict_absent_evidence_exits_nonzero(self):
        with tempfile.TemporaryDirectory() as td:
            absent_p, absent_b = Path(td) / "no-pilot", Path(td) / "no-base"
            lax = self.run_regression(absent_p, absent_b)
            self.assertEqual(lax.returncode, 0, lax.stdout)  # skip-to-success
            self.assertIn("SKIP", lax.stdout)
            strict = self.run_regression(absent_p, absent_b, "--strict")
            self.assertNotEqual(strict.returncode, 0, strict.stdout)
            self.assertIn("FAIL", strict.stdout)
            env_strict = self.run_regression(
                absent_p, absent_b,
                extra_env={"ALEPH_REGRESSION_STRICT": "1"})
            self.assertNotEqual(env_strict.returncode, 0, env_strict.stdout)

    def test_strict_present_evidence_passes_byte_comparison(self):
        pilot = Path(os.environ.get(
            "ALEPH_PILOT_DIR", Path.home() / "workspace/user/files"))
        baseline = Path(os.environ.get(
            "ALEPH_BASELINE_RUN",
            Path.home() / "workspace/aleph_ir/work/baseline/run"))
        if not all((pilot / n).exists()
                   for n in ("results.tsv", "adjudicated.tsv", "laws.tsv")):
            self.skipTest("pilot evidence absent locally; strict-present "
                          "byte comparison fenced (fixture test below "
                          "covers raw-byte semantics)")
        proc = self.run_regression(pilot, baseline, "--strict")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        for name in ("results.tsv", "adjudicated.tsv", "laws.tsv"):
            self.assertIn(f"PASS baseline reproduced {name} byte-identical",
                          proc.stdout)
            self.assertIn(f"PASS manifest pilot/{name} sha256", proc.stdout)

    def test_raw_byte_comparison_not_parsed_rows(self):
        # Same parsed rows, different bytes (trailing blank line):
        # parsed-row comparison would pass, raw-byte must FAIL.
        with tempfile.TemporaryDirectory() as td:
            pilot, baseline = Path(td) / "pilot", Path(td) / "base"
            pilot.mkdir(); baseline.mkdir()
            # Pilot-shaped headers so the harness reaches the baseline
            # byte-comparison branch (count checks FAIL, as expected).
            tsvs = {
                "results.tsv": "id\tAleph\tMath\tsame_body\tcheck\n"
                               "0\tA.f\tB.g\tTrue\tRFL\n",
                "adjudicated.tsv": "Aleph\tMath\tevidence\towner\n"
                                   "A.f\tB.g\tRFL\to\n",
                "laws.tsv": "role\nclassifier\n",
            }
            for name, tsv in tsvs.items():
                (pilot / name).write_text(tsv)
                (baseline / name).write_text(tsv + "\n")
            (baseline / "decl.jsonl").write_text(json.dumps(
                ["out/Aleph/F.olean", "A.f", "def", 0, None, None]) + "\n")
            manifest = Path(td) / "manifest.json"
            manifest.write_text(json.dumps(
                {"schema_version": 1, "artifacts": []}))
            proc = self.run_regression(pilot, baseline,
                                       "--manifest", str(manifest))
            self.assertIn("FAIL baseline reproduced results.tsv "
                          "byte-identical", proc.stdout)
            self.assertNotEqual(proc.returncode, 0)

    def test_manifest_digest_mismatch_fails(self):
        with tempfile.TemporaryDirectory() as td:
            pilot, baseline = Path(td) / "pilot", Path(td) / "base"
            pilot.mkdir(); baseline.mkdir()
            data = b"tampered\n"
            (pilot / "results.tsv").write_bytes(data)
            manifest = Path(td) / "manifest.json"
            manifest.write_text(json.dumps({
                "schema_version": 1,
                "artifacts": [{
                    "name": "results.tsv", "dir": "pilot",
                    "sha256": hashlib.sha256(b"original\n").hexdigest(),
                    "bytes": len(b"original\n"),
                    "status": "verified-locally"}]}))
            proc = self.run_regression(pilot, baseline,
                                       "--manifest", str(manifest))
            self.assertIn("FAIL manifest pilot/results.tsv sha256",
                          proc.stdout)
            self.assertNotEqual(proc.returncode, 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
