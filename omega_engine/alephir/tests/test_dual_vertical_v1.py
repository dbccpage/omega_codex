"""Targeted dual-vertical verification suite (Work Package A & B contracts).

AuthorityEffect: None.

Covers:
1. `ExportIR.lean` on Lean `v4.36.0` Mathlib `.olean` + `.olean.private` (`mul_inv_cancel_right`
   emitted as `"theorem"`, `module_private_checked: true`).
2. Rust `decl_dep` + `decl_structural_sig` (`conclusion_head`, `coercion_depth >= 5` on
   Mathlib `mul_inv_cancel_right`, `coercion_stripped_key` clustering `Group`/`AddGroup` leads).
3. Cross-language Python `index.py` <-> Rust `store.rs` compatibility with the additive
   `decl_dep` / `decl_structural_sig` tables (`PRAGMA user_version = 5` since review 1872 F3) plus
   real `proc.kill()` mid-stream crash recovery.
4. `analyze_families` and `query_deps` CLI/client envelope contracts.
"""
from __future__ import annotations

import hashlib
import json
import os
import sqlite3
import subprocess
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from aleph_ir.domain import ir
from aleph_ir.infrastructure import engine_client
from aleph_ir.infrastructure import index_builds as _ixb
from aleph_ir.infrastructure import index_schema as _ixs
from aleph_ir.infrastructure import corpus_export as _cpe
from aleph_ir.infrastructure import corpus_oleans as _cpo

REPO_ROOT = Path(__file__).resolve().parents[3]
EXPORT_IR = Path(__file__).resolve().parents[3] / "fm" / "lean" / "AlephIR" / "ExportIR.lean"
MATHLIB_GROUP_DEFS = (
    REPO_ROOT
    / "fm"
    / "lean"
    / "Math"
    / "MUB"
    / ".lake"
    / "packages"
    / "mathlib"
    / ".lake"
    / "build"
    / "lib"
    / "lean"
    / "Mathlib"
    / "Algebra"
    / "Group"
    / "Defs.olean"
)


class TestDualVerticalV1(unittest.TestCase):
    def test_build_qualified_lookup_never_binds_ambiguity(self) -> None:
        def row(name, environment, artifact, deps=()):
            return {
                "name": name, "module": "M", "kind": "def",
                "type_tree": ["c", [None, "Nat"], []],
                "deps_type": list(deps), "deps_body": [],
                "build_provenance": {
                    "source_sha256": "d" * 64,
                    "environment_sha256": environment * 64,
                    "artifact_sha256": artifact * 64,
                },
            }

        with tempfile.TemporaryDirectory() as td:
            db_path = Path(td) / "scopes.sqlite"
            entities = [
                row("M.root", "a", "1", ["M.target", "external"]),
                row("M.root", "b", "1", ["M.target", "external"]),
                row("M.target", "a", "1"),
                row("M.target", "b", "1"),
                row("M.target", "b", "2"),
            ]
            data = "".join(json.dumps(r) + "\n" for r in entities).encode()
            ingest = engine_client.ingest(db_path, jsonl_bytes=data, package="p", compiler="4.33.0")
            self.assertEqual(ingest.payload["declarations_inserted"], 5)
            self.assertEqual(engine_client.inspect_declaration(db_path, name="M.target").outcome, "refused")
            roots = engine_client.query(db_path, name="M.root").payload
            self.assertEqual({r["environment_sha256"] for r in roots}, {"a" * 64, "b" * 64})
            for root in roots:
                env = root["environment_sha256"]
                deps = engine_client.query_deps(db_path, "M.root", decl_id=root["id"], depth=1).payload
                targets = {n["name"]: n for n in deps["node_details"]}
                self.assertIn(env, targets["external"]["node_id"])
                self.assertEqual(targets["M.target"]["environment_sha256"], env)
                if env == "a" * 64:
                    self.assertEqual(targets["M.target"]["status"], "resolved")
                    self.assertIn("unverified_name_match", {e["binding"] for e in deps["edges"]})
                else:
                    self.assertEqual(targets["M.target"]["status"], "ambiguous")
                    self.assertIsNone(targets["M.target"]["decl_id"])
                    self.assertIn("ambiguous", {e["binding"] for e in deps["edges"]})

    def test_missing_dependency_metadata_is_not_empty_and_reingest_repairs_it(self) -> None:
        row = {"name": "M.t", "module": "M", "kind": "axiom",
               "type_tree": ["sort", ["0"]], "deps_body": []}
        with tempfile.TemporaryDirectory() as td:
            db_path = Path(td) / "metadata.sqlite"

            def ingest(record):
                return engine_client.ingest(db_path, jsonl_bytes=(json.dumps(record) + "\n").encode())

            self.assertEqual(ingest(row).outcome, "accepted")
            self.assertEqual(engine_client.analyze_families(db_path).outcome, "refused")
            self.assertFalse(engine_client.backfill(db_path).payload["index_coverage_complete"])
            self.assertEqual(ingest({**row, "deps_type": []}).payload["declarations_duplicate"], 1)
            self.assertTrue(engine_client.analyze_families(db_path).payload["index_coverage_complete"])

    def test_export_ir_v436_merges_olean_private(self) -> None:
        if not MATHLIB_GROUP_DEFS.is_file():
            self.skipTest("precompiled Mathlib Group/Defs.olean unavailable")
        proc = subprocess.run(
            [
                "elan", "run", "leanprover/lean4:v4.36.0",
                "lean", "--run", str(EXPORT_IR),
                "--max", "5",
                "--module", "Mathlib.Algebra.Group.Defs",
                str(MATHLIB_GROUP_DEFS),
            ],
            capture_output=True,
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", errors="replace")[:500])
        records = [
            json.loads(line)
            for line in proc.stdout.decode("utf-8").splitlines()
            if line.strip()
        ]
        by_name = {r["name"]: r for r in records}
        self.assertIn("mul_inv_cancel_right", by_name)
        mul_rec = by_name["mul_inv_cancel_right"]
        self.assertEqual(mul_rec["kind"], "theorem")
        self.assertTrue(mul_rec["extra"]["module_private_checked"])

        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "ml_probe.sqlite"
            jsonl = Path(td) / "ml_probe.jsonl"
            jsonl.write_bytes(proc.stdout)
            resp = engine_client.ingest(
                db, jsonl, compiler="leanprover/lean4:v4.36.0", package="mathlib"
            )
            self.assertEqual(resp.outcome, "accepted")
            self.assertGreater(resp.payload["sigs_inserted"], 0)
            self.assertGreater(resp.payload["deps_inserted"], 0)

            conn = sqlite3.connect(str(db))
            try:
                row = conn.execute(
                    """
                    SELECT s.conclusion_head, s.pi_depth, s.coercion_depth
                    FROM declaration d
                    JOIN decl_structural_sig s ON s.decl_id = d.id
                    WHERE d.name = 'mul_inv_cancel_right'
                    """
                ).fetchone()
            finally:
                conn.close()
            self.assertIsNotNone(row)
            self.assertEqual(row[0], "Eq")
            self.assertEqual(row[1], 4)
            self.assertGreaterEqual(row[2], 5)

    def test_analyze_families_and_query_deps_contract(self) -> None:
        mul_type = [
            "pi", 1, ["sort", ["s", ["u", 0]]],
            ["pi", 3, ["@", ["c", [None, "Group"], [["u", 0]]], ["v", 0]],
             ["pi", 0, ["v", 1], ["pi", 0, ["v", 2],
              ["@", ["@", ["@", ["c", [None, "Eq"], [["s", ["u", 0]]]], ["v", 3]],
                     ["@", ["@", ["c", [[None, "HMul"], "hMul"], []], ["v", 1]], ["v", 0]]],
               ["v", 1]]]]],
        ]
        add_type = [
            "pi", 1, ["sort", ["s", ["u", 0]]],
            ["pi", 3, ["@", ["c", [None, "AddGroup"], [["u", 0]]], ["v", 0]],
             ["pi", 0, ["v", 1], ["pi", 0, ["v", 2],
              ["@", ["@", ["@", ["c", [None, "Eq"], [["s", ["u", 0]]]], ["v", 3]],
                     ["@", ["@", ["c", [[None, "HAdd"], "hAdd"], []], ["v", 1]], ["v", 0]]],
               ["v", 1]]]]],
        ]
        rows = [
            {
                "module": "M.Mul",
                "name": "M.Mul.op_eq",
                "kind": "theorem",
                "level_params": ["u"],
                "type_tree": mul_type,
                "body_tree": None,
                "deps_type": ["Eq", "Group", "HMul.hMul"],
                "deps_body": [],
            },
            {
                "module": "M.Add",
                "name": "M.Add.op_eq",
                "kind": "theorem",
                "level_params": ["u"],
                "type_tree": add_type,
                "body_tree": None,
                "deps_type": ["Eq", "AddGroup", "HAdd.hAdd"],
                "deps_body": [],
            },
            {
                "module": "M.Use",
                "name": "M.Use.caller",
                "kind": "def",
                "level_params": [],
                "type_tree": ["c", [None, "Nat"], []],
                "body_tree": ["c", [[None, "M"], "Mul"], "op_eq"],
                "deps_type": ["Nat"],
                "deps_body": ["M.Mul.op_eq"],
            },
        ]
        jsonl_bytes = ("\n".join(json.dumps(r) for r in rows) + "\n").encode("utf-8")

        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "dual.sqlite"
            ing = engine_client.ingest(db, jsonl_bytes=jsonl_bytes, compiler="4.36.0", package="test")
            self.assertEqual(ing.outcome, "accepted")
            self.assertEqual(ing.payload["schema_version"], 5)
            self.assertEqual(ing.payload["sigs_inserted"], 3)
            self.assertEqual(ing.payload["deps_inserted"], 8)

            fam = engine_client.analyze_families(db, min_cluster=2, limit=10)
            self.assertEqual(fam.outcome, "accepted")
            self.assertEqual(fam.payload["old_head_constant_non_null"], 1)
            self.assertEqual(fam.payload["conclusion_head_non_null"], 3)
            self.assertEqual(len(fam.payload["exact_type_clusters"]), 0)
            self.assertEqual(len(fam.payload["coercion_stripped_clusters"]), 1)
            self.assertEqual(
                fam.payload["coercion_stripped_clusters"][0]["classification"],
                "structural-lead-only-not-equivalence",
            )

            fwd = engine_client.query_deps(db, "M.Use.caller", direction="forward", depth=2)
            self.assertEqual(fwd.outcome, "accepted")
            self.assertFalse(fwd.payload["truncated"])
            self.assertTrue(fwd.payload["index_coverage_complete"])
            fwd_names = {n["name"] for n in fwd.payload["node_details"]}
            self.assertIn("M.Mul.op_eq", fwd_names)
            self.assertIn("Eq", fwd_names)
            fwd_node_set = set(fwd.payload["nodes"])
            self.assertTrue(
                all(e["from_name"] in fwd_node_set and e["to_name"] in fwd_node_set for e in fwd.payload["edges"])
            )

            rev = engine_client.query_deps(db, "Eq", direction="reverse", depth=2, max_nodes=2)
            self.assertEqual(rev.outcome, "accepted")
            self.assertTrue(rev.payload["truncated"])
            rev_node_set = set(rev.payload["nodes"])
            self.assertTrue(
                all(e["from_name"] in rev_node_set and e["to_name"] in rev_node_set for e in rev.payload["edges"])
            )

            bad = engine_client.query_deps(db, "Eq", direction="sideways")
            self.assertEqual(bad.outcome, "refused")
            self.assertEqual(bad.exit_code, 11)

            # Python index.py reads Rust-created v4 DB with additive tables cleanly.
            conn = sqlite3.connect(str(db))
            try:
                _ixs.init_db(conn)
                found = _ixb.query_declarations(conn, module="M.Use")
                self.assertEqual([r["name"] for r in found], ["M.Use.caller"])
            finally:
                conn.close()

    def test_python_created_db_rust_appends_additive_tables_and_recovers_kill(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "compat.sqlite"
            conn = sqlite3.connect(str(db))
            try:
                _ixs.init_db(conn)
                rec = ir.DeclRecord(
                    module="Py.Mod",
                    name="Py.Mod.seed",
                    kind="def",
                    level_params=[],
                    type_tree=["c", [None, "Nat"], []],
                    body_tree=["nat", 1],
                    deps_type=["Nat"],
                    deps_body=[],
                )
                _ixb.ingest_records(conn, [rec])
            finally:
                conn.close()

            # Simulate real crash recovery via kill on a multi-batch Rust stream
            lines = [
                json.dumps({
                    "module": "Rs.Mod",
                    "name": f"Rs.Mod.d{i}",
                    "kind": "def",
                    "level_params": [],
                    "type_tree": ["c", [None, "Nat"], []],
                    "body_tree": ["nat", i],
                    "deps_type": ["Nat"],
                    "deps_body": [],
                })
                for i in range(60)
            ]
            jsonl_path = Path(td) / "stream.jsonl"
            jsonl_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

            exe = engine_client.locate_engine_binary()
            proc = subprocess.Popen(
                [str(exe), "ingest", "--db", str(db), "--input", str(jsonl_path), "--batch-size", "10"],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            try:
                proc.kill()
            finally:
                proc.communicate()

            # Restart completes cleanly with zero partial/FK corruption
            restarted = engine_client.ingest(db, jsonl_path, batch_size=10, compiler="4.33.0", package="rs")
            self.assertEqual(restarted.outcome, "accepted")
            self.assertEqual(restarted.payload["declarations_seen"], 60)

            conn = sqlite3.connect(str(db))
            try:
                self.assertEqual(conn.execute("PRAGMA user_version").fetchone()[0], 5)
                self.assertEqual(conn.execute("PRAGMA quick_check").fetchone()[0], "ok")
                self.assertEqual(conn.execute("PRAGMA foreign_key_check").fetchall(), [])
                total_decls = conn.execute("SELECT COUNT(*) FROM declaration").fetchone()[0]
                self.assertEqual(total_decls, 61)
                rs_sigs = conn.execute(
                    "SELECT COUNT(*) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.module='Rs.Mod'"
                ).fetchone()[0]
                self.assertEqual(rs_sigs, 60)
            finally:
                conn.close()

    def test_dv_r01_historical_v4_db_refuses_incomplete_analysis(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "legacy_v4.sqlite"
            conn = sqlite3.connect(str(db))
            try:
                _ixs.init_db(conn)
                rec = ir.DeclRecord(
                    module="Hist.Mod",
                    name="Hist.Mod.thm",
                    kind="theorem",
                    level_params=[],
                    type_tree=["c", [None, "Nat"], []],
                    body_tree=None,
                    deps_type=["Nat"],
                    deps_body=[],
                )
                _ixb.ingest_records(conn, [rec])
                conn.execute("DROP TABLE IF EXISTS decl_dep")
                conn.execute("DROP TABLE IF EXISTS decl_structural_sig")
                conn.commit()
            finally:
                conn.close()

            fam_ref = engine_client.analyze_families(db)
            self.assertEqual(fam_ref.outcome, "refused")
            self.assertEqual(fam_ref.payload["code"], "incomplete-index-coverage")

            dep_ref = engine_client.query_deps(db, "Hist.Mod.thm")
            self.assertEqual(dep_ref.outcome, "refused")
            self.assertEqual(dep_ref.payload["code"], "incomplete-index-coverage")

            bf = engine_client.backfill(db)
            self.assertEqual(bf.outcome, "accepted")
            self.assertTrue(bf.payload["index_coverage_complete"])

            fam_ok = engine_client.analyze_families(db)
            self.assertEqual(fam_ok.outcome, "accepted")
            self.assertTrue(fam_ok.payload["index_coverage_complete"])

    def test_dv_r02_duplicate_reingest_backfills_missing_sigs_and_deps(self) -> None:
        row = {
            "module": "Dup.Mod",
            "name": "Dup.Mod.thm",
            "kind": "theorem",
            "level_params": [],
            "type_tree": ["c", [None, "Nat"], []],
            "body_tree": None,
            "deps_type": ["Nat", "Eq"],
            "deps_body": [],
        }
        jsonl = (json.dumps(row) + "\n").encode("utf-8")
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "dup.sqlite"
            ing1 = engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0", package="pkg")
            self.assertEqual(ing1.outcome, "accepted")

            conn = sqlite3.connect(str(db))
            try:
                conn.execute("DELETE FROM decl_dep")
                conn.execute("DELETE FROM decl_structural_sig")
                conn.commit()
            finally:
                conn.close()

            self.assertEqual(engine_client.analyze_families(db).outcome, "refused")

            ing2 = engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0", package="pkg")
            self.assertEqual(ing2.outcome, "accepted")
            self.assertEqual(ing2.payload["declarations_inserted"], 0)
            self.assertEqual(ing2.payload["declarations_duplicate"], 1)
            self.assertEqual(ing2.payload["sigs_inserted"], 1)
            self.assertEqual(ing2.payload["deps_inserted"], 2)

            fam = engine_client.analyze_families(db)
            self.assertEqual(fam.outcome, "accepted")
            self.assertTrue(fam.payload["index_coverage_complete"])

    def test_dv_r03_backfill_idempotent(self) -> None:
        row = {
            "module": "Idem.Mod",
            "name": "Idem.Mod.x",
            "kind": "def",
            "level_params": [],
            "type_tree": ["c", [None, "Nat"], []],
            "body_tree": None,
            "deps_type": ["Nat"],
            "deps_body": [],
        }
        jsonl = (json.dumps(row) + "\n").encode("utf-8")
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "idem.sqlite"
            self.assertEqual(
                engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0", package="pkg").outcome,
                "accepted",
            )
            conn = sqlite3.connect(str(db))
            try:
                conn.execute("DELETE FROM decl_dep")
                conn.execute("DELETE FROM decl_structural_sig")
                conn.commit()
            finally:
                conn.close()

            b1 = engine_client.backfill(db)
            self.assertEqual(b1.outcome, "accepted")
            self.assertEqual(b1.payload["declarations_scanned"], 1)
            self.assertEqual(b1.payload["sigs_inserted"], 1)
            self.assertEqual(b1.payload["deps_inserted"], 1)
            self.assertTrue(b1.payload["index_coverage_complete"])

            b2 = engine_client.backfill(db)
            self.assertEqual(b2.outcome, "accepted")
            self.assertEqual(b2.payload["declarations_scanned"], 0)
            self.assertEqual(b2.payload["sigs_inserted"], 0)
            self.assertEqual(b2.payload["deps_inserted"], 0)
            self.assertTrue(b2.payload["index_coverage_complete"])

    def test_dv_r04_query_deps_no_dangling_edges(self) -> None:
        rows = [
            {
                "module": "G",
                "name": "G.A",
                "kind": "def",
                "type_tree": ["c", [None, "Nat"], []],
                "body_tree": None,
                "deps_type": ["G.B"],
                "deps_body": [],
            },
            {
                "module": "G",
                "name": "G.B",
                "kind": "def",
                "type_tree": ["c", [None, "Nat"], []],
                "body_tree": None,
                "deps_type": ["G.C"],
                "deps_body": [],
            },
            {
                "module": "G",
                "name": "G.C",
                "kind": "def",
                "type_tree": ["c", [None, "Nat"], []],
                "body_tree": None,
                "deps_type": [],
                "deps_body": [],
            },
        ]
        jsonl = ("\n".join(json.dumps(r) for r in rows) + "\n").encode("utf-8")
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "graph.sqlite"
            self.assertEqual(
                engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0", package="g").outcome,
                "accepted",
            )
            r1 = engine_client.query_deps(db, "G.A", direction="forward", depth=3, max_nodes=1)
            self.assertEqual(r1.outcome, "accepted")
            self.assertEqual(len(r1.payload["nodes"]), 1)
            self.assertEqual(r1.payload["edges"], [])
            self.assertTrue(r1.payload["truncated"])
            self.assertGreaterEqual(r1.payload["boundary_edges_omitted"], 1)

            r2 = engine_client.query_deps(db, "G.A", direction="forward", depth=3, max_nodes=2)
            self.assertEqual(r2.outcome, "accepted")
            node_set = set(r2.payload["nodes"])
            self.assertEqual(len(node_set), 2)
            self.assertTrue(
                all(e["from_name"] in node_set and e["to_name"] in node_set for e in r2.payload["edges"])
            )

    def test_dv_r05_distinct_environments_same_name_distinguishable(self) -> None:
        row_a = {
            "module": "Shared",
            "name": "Shared.thm",
            "kind": "theorem",
            "type_tree": ["c", [None, "Nat"], []],
            "body_tree": None,
            "deps_type": ["Dep.A"],
            "deps_body": [],
        }
        row_b = {
            "module": "Shared",
            "name": "Shared.thm",
            "kind": "theorem",
            "type_tree": ["c", [None, "Nat"], []],
            "body_tree": None,
            "deps_type": ["Dep.B"],
            "deps_body": [],
        }
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "envs.sqlite"
            self.assertEqual(
                engine_client.ingest(
                    db, jsonl_bytes=(json.dumps(row_a) + "\n").encode("utf-8"),
                    compiler="4.33.0", package="pkg_a", source_sha256="sa",
                ).outcome,
                "accepted",
            )
            self.assertEqual(
                engine_client.ingest(
                    db, jsonl_bytes=(json.dumps(row_b) + "\n").encode("utf-8"),
                    compiler="4.36.0", package="pkg_b", source_sha256="sb",
                ).outcome,
                "accepted",
            )
            both = engine_client.query_deps(db, "Shared.thm", direction="forward", depth=1)
            self.assertEqual(both.outcome, "accepted")
            roots = [n for n in both.payload["node_details"] if n["name"] == "Shared.thm"]
            self.assertEqual(len(roots), 2)
            self.assertNotEqual(roots[0]["node_id"], roots[1]["node_id"])

            scoped_a = engine_client.query_deps(
                db, "Shared.thm", direction="forward", depth=1,
                package="pkg_a", toolchain="4.33.0",
            )
            self.assertEqual(scoped_a.outcome, "accepted")
            names_a = {n["name"] for n in scoped_a.payload["node_details"]}
            self.assertIn("Dep.A", names_a)
            self.assertNotIn("Dep.B", names_a)

    def test_dv_r06_modified_source_not_build_verified(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            src_root = root / "src"
            olean_root = root / "build"
            src_file = src_root / "Foo" / "Bar.lean"
            olean_file = olean_root / "Foo" / "Bar.olean"
            src_file.parent.mkdir(parents=True)
            olean_file.parent.mkdir(parents=True)

            src_bytes = b"def x : Nat := 1\n"
            olean_bytes = b"fake-olean-bytes-v1"
            src_file.write_bytes(src_bytes)
            olean_file.write_bytes(olean_bytes)
            now = time.time()
            os.utime(src_file, (now - 10, now - 10))
            os.utime(olean_file, (now, now))

            # Without manifest, path existence alone is strictly source_matched.
            no_manifest = _cpo.classify_olean_artifacts([src_root], olean_root)
            self.assertEqual(len(no_manifest["build_verified"]), 0)
            self.assertEqual(len(no_manifest["source_matched"]), 1)
            self.assertEqual(no_manifest["source_matched"][0]["reason"], "no-build-provenance-manifest")

            manifest = {
                "Foo/Bar": {
                    "source_sha256": hashlib.sha256(src_bytes).hexdigest(),
                    "olean_sha256": hashlib.sha256(olean_bytes).hexdigest(),
                    "toolchain": "leanprover/lean4:v4.33.0",
                }
            }
            verified = _cpo.classify_olean_artifacts(
                [src_root], olean_root,
                provenance_manifest=manifest,
                expected_toolchain="leanprover/lean4:v4.33.0",
            )
            self.assertEqual(len(verified["build_verified"]), 1)
            self.assertEqual(len(verified["source_matched"]), 0)

            # Modify source after olean timestamp -> downgraded to source_matched.
            src_file.write_bytes(b"def x : Nat := 2\n")
            os.utime(src_file, (now + 10, now + 10))
            stale = _cpo.classify_olean_artifacts(
                [src_root], olean_root,
                provenance_manifest=manifest,
                expected_toolchain="leanprover/lean4:v4.33.0",
            )
            self.assertEqual(len(stale["build_verified"]), 0)
            self.assertEqual(len(stale["source_matched"]), 1)
            self.assertEqual(stale["source_matched"][0]["reason"], "source-newer-than-olean")

    def test_dv_r07_failed_export_emits_incomplete_module_receipts(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            src = root / "Bad.lean"
            olean = root / "Bad.olean"
            out_jsonl = root / "out.jsonl"
            src.write_text("-- bad\n", encoding="utf-8")
            olean.write_bytes(b"not-a-valid-olean")
            pair = _cpo.OleanPair(module="Bad", olean_path=olean, source_path=src)

            class _FakeProc:
                returncode = 1
                _handle = 0

                def __init__(self, _cmd, *, stdout, stderr):
                    valid = json.dumps({
                        "module": "Bad",
                        "source_file": str(olean),
                        "name": "Bad.ok",
                        "kind": "def",
                        "type_tree": ["c", [None, "Nat"], []],
                        "body_tree": None,
                    }).encode("utf-8")
                    stdout.write(valid + b"\n{truncated-json\n")
                    stderr.write(b"simulated batch failure\n")

                def wait(self, timeout=None):
                    return self.returncode

            with mock.patch("aleph_ir.infrastructure.corpus_export.subprocess.Popen", _FakeProc):
                summary = _cpe.export_oleans_batched(
                    [pair], out_jsonl, toolchain="leanprover/lean4:v4.36.0", chunk_size=1
                )

            self.assertFalse(summary["complete"])
            self.assertFalse(summary["export_complete"])
            self.assertEqual(summary["completeness_status"], "partial")
            self.assertEqual(summary["records_emitted"], 1)
            self.assertEqual(summary["omitted_body_records"], 1)
            self.assertEqual(summary["failed_records"], 1)
            self.assertEqual(len(summary["incomplete_module_receipts"]), 1)
            receipt = summary["incomplete_module_receipts"][0]
            self.assertEqual(receipt["module"], "Bad")
            self.assertEqual(receipt["status"], "incomplete")
            self.assertEqual(receipt["accepted_records"], 1)
            self.assertEqual(receipt["omitted_body_records"], 1)
            self.assertEqual(receipt["failed_records"], 1)
            self.assertIn("Bad", summary["module_reconciliation"])
            self.assertFalse(summary["module_reconciliation"]["Bad"]["complete"])

    def test_dv_r08_coda_consolidation_lean_targets_verified(self) -> None:
        one_dir = REPO_ROOT / "atlas" / "ANA-000-ALEPH" / "lean4"
        # One/8.0.WitnessedDifference was deleted in PR #1584 consolidation;
        # its canonical owners are the fm WitnessedDifference modules.
        self.assertFalse((one_dir / "AlephCore" / "8.0.WitnessedDifference.lean").exists())
        canonical_core = (
            REPO_ROOT
            / "fm" / "lean" / "Math" / "Imported" / "WitnessedDifference"
            / "WitnessedDifference" / "Core.lean"
        )
        self.assertTrue(canonical_core.is_file(), f"missing {canonical_core}")
        self.assertNotIn("sorry", canonical_core.read_text(encoding="utf-8"))
        # The AlephCore tree moved to fm/lean/Aleph/Core (one lakefile for fm).
        core_dir = REPO_ROOT / "fm" / "lean" / "Aleph" / "Core"
        targets = (
            ("8.1.CodaPrimitiveAxiomatics", core_dir / "8.1.CodaPrimitiveAxiomatics.lean"),
        )
        lakefile = (REPO_ROOT / "fm" / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for mod_name, path in targets:
            self.assertTrue(path.is_file(), f"missing {path}")
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("sorry", text, f"unexpected sorry in {path}")
            self.assertIn(mod_name, lakefile, f"{mod_name} missing from lakefile.toml")

    def test_dv_r09_existing_sig_missing_deps_refuses(self) -> None:
        row = {
            "module": "M",
            "name": "M.thm",
            "kind": "theorem",
            "type_tree": ["c", [None, "Nat"], []],
            "body_tree": None,
            "deps_type": ["Dep.A", "Dep.B"],
            "deps_body": [],
        }
        jsonl = (json.dumps(row) + "\n").encode("utf-8")
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "sig_no_deps.sqlite"
            self.assertEqual(
                engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0", package="pkg").outcome,
                "accepted",
            )
            conn = sqlite3.connect(str(db))
            try:
                conn.execute("DELETE FROM decl_dep")
                conn.commit()
            finally:
                conn.close()

            fam = engine_client.analyze_families(db)
            self.assertEqual(fam.outcome, "refused")
            self.assertEqual(fam.payload["code"], "incomplete-index-coverage")
            dep = engine_client.query_deps(db, "M.thm")
            self.assertEqual(dep.outcome, "refused")
            self.assertEqual(dep.payload["code"], "incomplete-index-coverage")

    def test_dv_r10_backfill_repairs_missing_deps_despite_existing_sig(self) -> None:
        row = {
            "module": "M",
            "name": "M.thm",
            "kind": "theorem",
            "type_tree": ["c", [None, "Nat"], []],
            "body_tree": None,
            "deps_type": ["Dep.A", "Dep.B"],
            "deps_body": [],
        }
        jsonl = (json.dumps(row) + "\n").encode("utf-8")
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "repair_deps.sqlite"
            self.assertEqual(
                engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0", package="pkg").outcome,
                "accepted",
            )
            conn = sqlite3.connect(str(db))
            try:
                conn.execute("DELETE FROM decl_dep")
                conn.commit()
            finally:
                conn.close()

            bf = engine_client.backfill(db)
            self.assertEqual(bf.outcome, "accepted")
            self.assertEqual(bf.payload["declarations_scanned"], 1)
            self.assertEqual(bf.payload["sigs_inserted"], 0)
            self.assertEqual(bf.payload["deps_inserted"], 2)
            self.assertTrue(bf.payload["index_coverage_complete"])

            fam = engine_client.analyze_families(db)
            self.assertEqual(fam.outcome, "accepted")
            self.assertEqual(fam.payload["total_dep_edges"], 2)

            bf2 = engine_client.backfill(db)
            self.assertEqual(bf2.outcome, "accepted")
            self.assertEqual(bf2.payload["declarations_scanned"], 0)
            self.assertEqual(bf2.payload["deps_inserted"], 0)
            self.assertTrue(bf2.payload["index_coverage_complete"])

    def test_dv_r11_dependency_free_decl_passes_coverage(self) -> None:
        row = {
            "module": "M",
            "name": "M.leaf",
            "kind": "axiom",
            "type_tree": ["sort", ["0"]],
            "body_tree": None,
            "deps_type": [],
            "deps_body": [],
        }
        jsonl = (json.dumps(row) + "\n").encode("utf-8")
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "zero_deps.sqlite"
            self.assertEqual(
                engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0", package="pkg").outcome,
                "accepted",
            )
            fam = engine_client.analyze_families(db)
            self.assertEqual(fam.outcome, "accepted")
            self.assertTrue(fam.payload["index_coverage_complete"])
            self.assertEqual(fam.payload["total_dep_edges"], 0)

            dep = engine_client.query_deps(db, "M.leaf")
            self.assertEqual(dep.outcome, "accepted")
            self.assertTrue(dep.payload["index_coverage_complete"])
            self.assertEqual(dep.payload["edges"], [])

    def test_dv_r12_equal_dep_count_different_set_refuses_and_backfill_repairs(self) -> None:
        row = {
            "module": "M",
            "name": "M.thm",
            "kind": "theorem",
            "type_tree": ["c", [None, "Nat"], []],
            "body_tree": None,
            "deps_type": ["Dep.A", "Dep.B"],
            "deps_body": [],
        }
        jsonl = (json.dumps(row) + "\n").encode("utf-8")
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "dep_mismatch.sqlite"
            self.assertEqual(
                engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0", package="pkg").outcome,
                "accepted",
            )
            conn = sqlite3.connect(str(db))
            try:
                conn.execute("UPDATE decl_dep SET target_name='Dep.C' WHERE target_name='Dep.B'")
                conn.commit()
            finally:
                conn.close()

            fam_ref = engine_client.analyze_families(db)
            self.assertEqual(fam_ref.outcome, "refused")
            self.assertEqual(fam_ref.payload["code"], "incomplete-index-coverage")
            dep_ref = engine_client.query_deps(db, "M.thm")
            self.assertEqual(dep_ref.outcome, "refused")
            self.assertEqual(dep_ref.payload["code"], "incomplete-index-coverage")

            bf = engine_client.backfill(db)
            self.assertEqual(bf.outcome, "accepted")
            self.assertEqual(bf.payload["declarations_scanned"], 1)
            self.assertTrue(bf.payload["index_coverage_complete"])

            dep_ok = engine_client.query_deps(db, "M.thm")
            self.assertEqual(dep_ok.outcome, "accepted")
            names = {n["name"] for n in dep_ok.payload["node_details"]}
            self.assertIn("Dep.A", names)
            self.assertIn("Dep.B", names)
            self.assertNotIn("Dep.C", names)


if __name__ == "__main__":
    unittest.main()
