"""R13 cross-language SQLite compatibility & R15 real-process crash recovery tests.

AuthorityEffect: None.

Verifies:
1. Python creates DB -> Rust queries & inspects with round-trip verification.
2. Rust creates DB -> Python queries & resolves expressions with round-trip verification.
3. Python creates DB -> Rust appends new declarations -> both see the union.
4. Rust creates DB -> Python appends & invalidates a module -> Rust excludes stale rows.
5. Duplicate ingestion is idempotent across active rows.
6. Incompatible PRAGMA user_version is refused without migrating in place.
7. Distinct version separation in corpus_snapshot (storage / representation / corpus contract).
8. Unexpected process termination (kill/terminate) mid-stream at two transaction boundaries,
   followed by restart, yields the exact logical corpus of an uninterrupted ingest with
   PRAGMA integrity_check == 'ok' and empty PRAGMA foreign_key_check.
"""
from __future__ import annotations

import json
import sqlite3
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

from aleph_ir.domain import ir
from aleph_ir.infrastructure import engine_client, index
from aleph_ir.infrastructure import index_builds as _ixb
from aleph_ir.infrastructure import index_schema as _ixs
from aleph_ir.infrastructure import index_expr as _ixx


def _make_row(module: str, name: str, kind: str = "def", n: int = 0) -> dict:
    return {
        "module": module,
        "name": name,
        "kind": kind,
        "level_params": [],
        "type_tree": ["c", [None, "Nat"], []],
        "body_tree": ["nat", n],
    }


def _to_decl(row: dict) -> ir.DeclRecord:
    return ir.DeclRecord.from_json(row)


def _logical_snapshot(db_path: Path) -> tuple[list[tuple], int]:
    conn = sqlite3.connect(db_path)
    try:
        rows = conn.execute(
            "SELECT module, name, kind, universe_count, exact_key, type_key, "
            "skeleton_key, head_constant, stale FROM declaration "
            "ORDER BY module, name, stale"
        ).fetchall()
        node_count = conn.execute("SELECT COUNT(*) FROM expr_node").fetchone()[0]
        return rows, node_count
    finally:
        conn.close()


class TestStoreCompatAndRecovery(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_python_creates_rust_reads_and_appends(self) -> None:
        db = self.root / "py_first.sqlite"
        r1 = _make_row("Aleph.Py", "Aleph.Py.one", n=1)
        r2 = _make_row("Aleph.Py", "Aleph.Py.two", n=2)
        conn = _ixs.connect(str(db))
        _ixs.init_db(conn)
        mb_id = _ixb.upsert_module_build(
            conn, "Aleph.Py", source_sha256="", package="aleph",
            checked_toolchain="4.33.0",
        )
        _ixb.ingest_records(conn, [_to_decl(r1), _to_decl(r2)], module_build_id=mb_id)
        conn.close()

        # Rust reads Python-created DB
        q = engine_client.query(db, module="Aleph.Py", limit=20)
        self.assertEqual(q.outcome, "accepted")
        self.assertEqual({d["name"] for d in q.payload}, {"Aleph.Py.one", "Aleph.Py.two"})

        insp = engine_client.inspect_declaration(db, name="Aleph.Py.one", module="Aleph.Py")
        self.assertEqual(insp.outcome, "accepted")
        self.assertTrue(insp.payload["verified_round_trip"])
        self.assertEqual(insp.payload["body_tree"], ["nat", 1])

        # Rust appends a new declaration and re-ingests r1 (duplicate)
        r3 = _make_row("Aleph.Rs", "Aleph.Rs.three", n=3)
        jsonl = ("\n".join(json.dumps(r) for r in (r1, r3)) + "\n").encode("utf-8")
        ing = engine_client.ingest(
            db,
            jsonl_bytes=jsonl,
            compiler="4.33.0",
            exporter="ExportIR",
            package="aleph",
        )
        self.assertEqual(ing.outcome, "accepted")
        self.assertEqual(ing.payload["declarations_inserted"], 1)
        self.assertEqual(ing.payload["declarations_duplicate"], 1)
        self.assertEqual(ing.payload["schema_version"], 4)
        self.assertEqual(ing.payload["representation_version"], "expr-node-v2")
        self.assertEqual(ing.payload["corpus_contract_version"], "export-ir-v1")

        # Both engines observe the union
        conn = _ixs.connect(str(db))
        py_hits = _ixb.query_declarations(conn, limit=20)
        self.assertEqual(
            {d["name"] for d in py_hits},
            {"Aleph.Py.one", "Aleph.Py.two", "Aleph.Rs.three"},
        )
        conn.close()

    def test_rust_creates_python_reads_appends_and_invalidates(self) -> None:
        db = self.root / "rs_first.sqlite"
        r1 = _make_row("Aleph.M1", "Aleph.M1.a", n=10)
        r2 = _make_row("Aleph.M2", "Aleph.M2.b", n=20)
        jsonl = ("\n".join(json.dumps(r) for r in (r1, r2)) + "\n").encode("utf-8")
        ing = engine_client.ingest(
            db,
            jsonl_bytes=jsonl,
            compiler="4.33.0",
            exporter="ExportIR",
            package="aleph",
        )
        self.assertEqual(ing.outcome, "accepted")

        # Python reads & resolves expression DAG from Rust-created DB
        conn = _ixs.connect(str(db))
        hits = _ixb.query_declarations(conn, module="Aleph.M1", limit=10)
        self.assertEqual(len(hits), 1)
        row_roots = conn.execute(
            "SELECT type_root, body_root FROM declaration WHERE name='Aleph.M1.a'"
        ).fetchone()
        self.assertEqual(_ixx.resolve_expr(conn, row_roots[0]), r1["type_tree"])
        self.assertEqual(_ixx.resolve_expr(conn, row_roots[1]), r1["body_tree"])

        # Verify distinct version columns exist in corpus_snapshot
        snap = conn.execute(
            "SELECT representation_version, corpus_contract_version, status FROM corpus_snapshot"
        ).fetchone()
        self.assertEqual(snap, ("expr-node-v2", "export-ir-v1", "complete"))

        # Python appends r3 and invalidates Aleph.M1
        r3 = _make_row("Aleph.M3", "Aleph.M3.c", n=30)
        _ixb.ingest_records(conn, [_to_decl(r3)])
        stale_count = _ixb.invalidate_module(conn, "Aleph.M1")
        self.assertEqual(stale_count, 1)
        conn.close()

        # Rust query excludes invalidated Aleph.M1 and sees active M2 + M3
        q = engine_client.query(db, limit=20)
        self.assertEqual(q.outcome, "accepted")
        self.assertEqual({d["name"] for d in q.payload}, {"Aleph.M2.b", "Aleph.M3.c"})

    def test_incompatible_schema_version_refused(self) -> None:
        db = self.root / "v2.sqlite"
        conn = sqlite3.connect(db)
        conn.execute("CREATE TABLE declaration(id INTEGER PRIMARY KEY)")
        conn.execute("PRAGMA user_version = 2")
        conn.commit()
        conn.close()

        jsonl = (json.dumps(_make_row("M", "M.x", n=1)) + "\n").encode("utf-8")
        res = engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0")
        self.assertEqual(res.outcome, "refused")
        self.assertEqual(res.payload["code"], "incompatible-schema-version")

    def test_real_process_kill_and_restart_recovery_two_boundaries(self) -> None:
        rows = [_make_row(f"Aleph.Mod{i // 20}", f"Aleph.Mod{i // 20}.d{i}", n=i) for i in range(400)]
        corpus_path = self.root / "corpus_400.jsonl"
        corpus_bytes = ("\n".join(json.dumps(r) for r in rows) + "\n").encode("utf-8")
        corpus_path.write_bytes(corpus_bytes)

        db_clean = self.root / "clean.sqlite"
        clean_res = engine_client.ingest(
            db_clean, corpus_path, compiler="4.33.0", exporter="ExportIR", package="aleph", batch_size=5
        )
        self.assertEqual(clean_res.outcome, "accepted")
        expected_rows, expected_nodes = _logical_snapshot(db_clean)

        exe = engine_client.locate_engine_binary()
        lines = [json.dumps(r).encode("utf-8") + b"\n" for r in rows]

        for label, kill_after in (("early", 35), ("mid", 180)):
            db_crash = self.root / f"crash_{label}.sqlite"
            proc = subprocess.Popen(
                [
                    str(exe),
                    "ingest",
                    "--db", str(db_crash),
                    "--input", "-",
                    "--compiler", "4.33.0",
                    "--exporter", "ExportIR",
                    "--package", "aleph",
                    "--batch-size", "5",
                ],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            assert proc.stdin is not None
            try:
                for idx, chunk in enumerate(lines):
                    proc.stdin.write(chunk)
                    if idx % 5 == 0:
                        proc.stdin.flush()
                        time.sleep(0.004)
                    if idx == kill_after:
                        proc.kill()
                        break
            except BrokenPipeError:
                pass
            proc.wait(timeout=10)
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                if stream is not None:
                    stream.close()
            self.assertNotEqual(proc.returncode, 0)

            # Check DB integrity immediately after kill
            conn = sqlite3.connect(db_crash)
            try:
                integ = conn.execute("PRAGMA integrity_check").fetchone()[0]
                fks = conn.execute("PRAGMA foreign_key_check").fetchall()
                self.assertEqual(integ, "ok", f"{label}: integrity_check failed")
                self.assertEqual(fks, [], f"{label}: dangling foreign keys after kill")
            finally:
                conn.close()

            # Restart ingestion to completion
            resumed = engine_client.ingest(
                db_crash, corpus_path, compiler="4.33.0", exporter="ExportIR", package="aleph", batch_size=5
            )
            self.assertEqual(resumed.outcome, "accepted", f"{label}: {resumed}")
            actual_rows, actual_nodes = _logical_snapshot(db_crash)
            self.assertEqual(actual_rows, expected_rows, f"{label}: logical declarations differ")
            self.assertEqual(actual_nodes, expected_nodes, f"{label}: expr_node count differs")

            conn = sqlite3.connect(db_crash)
            try:
                self.assertEqual(conn.execute("PRAGMA integrity_check").fetchone()[0], "ok")
                self.assertEqual(conn.execute("PRAGMA foreign_key_check").fetchall(), [])
                snap = conn.execute(
                    "SELECT records_seen, status FROM corpus_snapshot ORDER BY id DESC LIMIT 1"
                ).fetchone()
                self.assertEqual(snap, (400, "complete"))
            finally:
                conn.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
