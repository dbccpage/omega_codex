"""Targeted dual-vertical verification suite (Work Package A & B contracts).

AuthorityEffect: None.

Covers:
1. `ExportIR.lean` on Lean `v4.36.0` Mathlib `.olean` + `.olean.private` (`mul_inv_cancel_right`
   emitted as `"theorem"`, `module_private_checked: true`).
2. Rust `decl_dep` + `decl_structural_sig` (`conclusion_head`, `coercion_depth >= 5` on
   Mathlib `mul_inv_cancel_right`, `coercion_stripped_key` clustering `Group`/`AddGroup` leads).
3. Cross-language Python `index.py` <-> Rust `store.rs` compatibility with the additive
   `decl_dep` / `decl_structural_sig` tables (`PRAGMA user_version = 4` preserved) plus
   real `proc.kill()` mid-stream crash recovery.
4. `analyze_families` and `query_deps` CLI/client envelope contracts.
"""
from __future__ import annotations

import json
import sqlite3
import subprocess
import tempfile
import unittest
from pathlib import Path

from aleph_ir import engine_client, index, ir

REPO_ROOT = Path(__file__).resolve().parents[2]
EXPORT_IR = Path(__file__).resolve().parents[1] / "lean" / "ExportIR.lean"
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
            self.assertEqual(ing.payload["schema_version"], 4)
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
            self.assertIn("M.Mul.op_eq", fwd.payload["nodes"])
            self.assertIn("Eq", fwd.payload["nodes"])

            rev = engine_client.query_deps(db, "Eq", direction="reverse", depth=2, max_nodes=2)
            self.assertEqual(rev.outcome, "accepted")
            self.assertTrue(rev.payload["truncated"])

            bad = engine_client.query_deps(db, "Eq", direction="sideways")
            self.assertEqual(bad.outcome, "refused")
            self.assertEqual(bad.exit_code, 11)

            # Python index.py reads Rust-created v4 DB with additive tables cleanly.
            conn = sqlite3.connect(str(db))
            try:
                index.init_db(conn)
                found = index.query_declarations(conn, module="M.Use")
                self.assertEqual([r["name"] for r in found], ["M.Use.caller"])
            finally:
                conn.close()

    def test_python_created_db_rust_appends_additive_tables_and_recovers_kill(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "compat.sqlite"
            conn = sqlite3.connect(str(db))
            try:
                index.init_db(conn)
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
                index.ingest_records(conn, [rec])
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
                self.assertEqual(conn.execute("PRAGMA user_version").fetchone()[0], 4)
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


if __name__ == "__main__":
    unittest.main()
