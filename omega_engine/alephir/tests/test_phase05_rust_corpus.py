"""Phase 05 (TARGET 005): Rust corpus orchestration against the Python reference.

AuthorityEffect: None.

* The shared import-header cases file still equals what the Python oracle
  (`module_identity.parse_import_facts`) produces, so the Rust test
  `src/alephir/tests/r8_phase05_import_header.rs` checks the current grammar.
* `aleph-ir sync` and `Inventory.scan` agree, path by path, on sha256,
  module, imports, modifiers, side imports, anomaly count and the dep-fp/v1
  closure (fingerprint, certificate, status, reasons): on a synthetic tree
  with cycles, side files, anomalies, missing and external imports, and on
  the real `fm/lean/Aleph` tree.
* The Python defect TARGET 005 names is reproduced: an unchanged rescan
  re-reads every file in Python; the Rust sync reads none.
* Export-pool shard and receipt digests recorded in SQLite are recomputed
  here, and receipts kept by a live pool pass `validate_receipt` (F04).
"""
from __future__ import annotations

import builtins
import hashlib
import json
import os
import sqlite3
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

from aleph_ir.infrastructure import executables
from aleph_ir.domain.module_identity import IMPORT_PARSER_VERSION, parse_import_facts
from aleph_ir.infrastructure import inventory_store
from aleph_ir.infrastructure.engine_client import EngineClientError, locate_engine_binary
from aleph_ir.infrastructure.inventory_store import Inventory

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
CASES = HERE / "fixtures" / "import_header_v3" / "cases.json"
ALEPH = REPO / "fm" / "lean" / "Aleph"
FM_LEAN = REPO / "fm" / "lean"


def _binary():
    try:
        return locate_engine_binary()
    except EngineClientError as exc:  # pragma: no cover - environment
        raise unittest.SkipTest(f"aleph-ir not built: {exc}") from exc


def _old(path: Path):
    t = time.time() - 3600
    os.utime(path, (t, t))


def _write(root: Path, rel: str, text: str):
    p = root / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding="utf-8")
    _old(p)


def _sync(binary, root: Path, db: Path, module_root: Path | None = None):
    cmd = [str(binary), "sync", "--root", str(root), "--db", str(db)]
    if module_root is not None:
        cmd += ["--module-root", str(module_root)]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    env = json.loads(proc.stdout)
    if proc.returncode != 0 or env.get("outcome") != "accepted":
        raise AssertionError(f"sync failed {proc.returncode}: {proc.stdout} {proc.stderr}")
    return env["payload"]


def _rust_rows(db: Path) -> dict:
    conn = sqlite3.connect(db)
    try:
        rows = conn.execute(
            "SELECT f.path, f.sha256, f.module, f.imports_json, f.side_imports_json, "
            "f.modifiers_json, f.anomalies, c.fingerprint, c.certificate, c.status, "
            "c.reasons_json FROM sync_file f JOIN sync_closure c USING(path)").fetchall()
    finally:
        conn.close()
    return {r[0]: (r[1], r[2], json.loads(r[3]), json.loads(r[4]), json.loads(r[5]),
                   r[6], r[7], r[8], r[9], json.loads(r[10])) for r in rows}


def _python_rows(root: Path, db: Path, module_root: Path | None = None) -> dict:
    inv = Inventory(str(db))
    try:
        inv.scan(str(root), module_root=str(module_root) if module_root else "")
        out = {}
        for path, raw in inv.conn.execute("SELECT path, record_json FROM inventory_state"):
            d = json.loads(raw)
            if d.get("classification") == "missing":
                continue
            out[path] = (d["sha256"], d["module"], d["imports"], d["non_lean_imports"],
                         d["import_modifiers"], d["import_parse_anomalies"],
                         d["import_closure_digest"], d["closure_certificate"],
                         d["closure_status"], d["closure_incomplete_reasons"])
        return out
    finally:
        inv.close()


class SharedCasesFile(unittest.TestCase):
    def test_cases_file_matches_python_oracle(self):
        doc = json.loads(CASES.read_text(encoding="utf-8"))
        self.assertEqual(doc["parser_version"], IMPORT_PARSER_VERSION)
        self.assertGreaterEqual(len(doc["cases"]), 50)
        for case in doc["cases"]:
            targets, mods, anomalies = parse_import_facts(
                case["text"], lean_header_only=case["lean_header_only"])
            self.assertEqual((targets, mods, anomalies),
                             (case["targets"], case["modifiers"], case["anomalies"]),
                             case["text"])


class SyncParity(unittest.TestCase):
    def setUp(self):
        self.binary = _binary()
        self.tmp = tempfile.TemporaryDirectory()
        self.base = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def _synthetic(self) -> Path:
        root = self.base / "tree"
        _write(root, "Pkg/A.lean", "import Pkg.B\nimport Std.Data\n")
        _write(root, "Pkg/B.lean", "import Pkg.A\n")  # cycle
        _write(root, "Pkg/C.lean", "import Pkg.C\n")  # self-loop
        _write(root, "Pkg/D.lean", "module\npublic meta import all Pkg.«E-x»\nimport Pkg.Gone\n")
        _write(root, "Pkg/E-x.lean", "theorem e : True := trivial\n")
        _write(root, "Pkg/F.lean", "import Pkg.A B\n")  # anomaly
        _write(root, "Pkg/G.lean", "\ufeffimport Pkg.A\n")  # BOM anomaly
        _write(root, "Pkg/H.lean", "import Pkg.D\nimport Pkg.F\n")
        _write(root, "Pkg/notes.txt", "see import Pkg.A in the docs\n")
        _write(root, "Pkg/Weird.LEAN", "import Pkg.A\n")
        _write(root, "Other/Deep/Z.lean", "import Pkg.H\nimport Mathlib.Tactic\n")
        return root

    def test_synthetic_tree_parity(self):
        root = self._synthetic()
        rust = _sync(self.binary, root, self.base / "rust.db")
        self.assertEqual(rust["files_seen"], 11)
        py = _python_rows(root, self.base / "py.db")
        rs = _rust_rows(self.base / "rust.db")
        self.assertEqual(set(py), set(rs))
        for path in sorted(py):
            self.assertEqual(rs[path], py[path], path)
        statuses = {v[8] for v in rs.values()}
        self.assertEqual(statuses, {"complete", "incomplete"})

    def test_real_aleph_tree_parity(self):
        if not ALEPH.is_dir():  # pragma: no cover - sparse checkout
            self.skipTest("fm/lean/Aleph not in this checkout")
        _sync(self.binary, ALEPH, self.base / "rust.db", FM_LEAN)
        py = _python_rows(ALEPH, self.base / "py.db", FM_LEAN)
        rs = _rust_rows(self.base / "rust.db")
        self.assertGreater(len(py), 3000)
        self.assertEqual(set(py), set(rs))
        bad = [p for p in py if py[p] != rs[p]]
        self.assertEqual(bad, [])

    def test_python_rescan_rereads_every_file_rust_reads_none(self):
        root = self._synthetic()
        db = self.base / "py.db"
        inv = Inventory(str(db))
        inv.scan(str(root))
        reads = []
        real_open = builtins.open

        def counting_open(file, mode="r", *args, **kwargs):
            if "b" in mode and str(file).startswith(str(root)):
                reads.append(file)
            return real_open(file, mode, *args, **kwargs)

        inventory_store.open = counting_open  # module-global shadow
        try:
            stats = inv.scan(str(root))
        finally:
            del inventory_store.open
            inv.close()
        self.assertEqual(stats["processed"], 0)  # nothing changed ...
        self.assertEqual(len(reads), 11)  # ... yet every file was read again
        rust_db = self.base / "rust.db"
        _sync(self.binary, root, rust_db)
        again = _sync(self.binary, root, rust_db)
        self.assertEqual(again["files_read"], 0)
        self.assertEqual(again["fact_rows_written"], 0)
        self.assertEqual(again["closure_rows_written"], 0)


FAKE_EXPORTER = """#!/bin/sh
shift
while [ $# -gt 2 ]; do shift; done
SHA=$(sha256sum "$2" | cut -d' ' -f1)
echo "{\\"module\\":\\"$1\\",\\"name\\":\\"$1.a\\",\\"source_file\\":\\"$2\\"}"
echo "{\\"schema\\":\\"aleph_ir.export_receipt/v2\\",\\"module_identity\\":\\"$1\\",\\"requested_artifact\\":\\"$2\\",\\"artifact_digest\\":\\"$SHA\\",\\"provenance\\":{\\"hash_alg\\":\\"sha256\\",\\"loaded_modules\\":[\\"Init\\",\\"$1\\"]}}" >&2
"""

LEAN_BIN = Path(os.environ.get("LEAN_BIN_DIR", str(executables.default_elan_bindir())))
EXPORTER = executables.lake_build_bin(FM_LEAN, "aleph-export-ir")
OLEAN_ROOT = FM_LEAN / ".lake" / "build" / "lib" / "lean"


def _lean_env():
    env = dict(os.environ)
    if executables.tool_path(LEAN_BIN, "lean").is_file():
        env["PATH"] = f"{LEAN_BIN}{os.pathsep}{env.get('PATH', '')}"
    return env


def _lean_available(env) -> bool:
    try:
        return subprocess.run(["lean", "--print-libdir"], env=env, capture_output=True,
                              check=False).returncode == 0
    except OSError:
        return False


@unittest.skipIf(os.name == "nt", "stand-in exporter is a POSIX shell script")
class ExportPoolDigests(unittest.TestCase):
    def test_recorded_shard_and_receipt_digests_recompute(self):
        binary = _binary()
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            src, lib, tc = base / "src", base / "lib", base / "toolchain"
            _write(tc, "Init.olean", "core")
            for name in ("A", "B", "C"):
                _write(src, f"Pkg/{name}.lean", "theorem t : True := trivial\n")
                _write(lib, f"Pkg/{name}.olean", f"olean {name}")
            exe = base / "fake-export"
            exe.write_text(FAKE_EXPORTER, encoding="utf-8")
            exe.chmod(0o755)
            db = base / "sync.db"
            _sync(binary, src, db)
            proc = subprocess.run(
                [str(binary), "export-pool", "--sync-db", str(db), "--olean-root", str(lib),
                 "--out", str(base / "out"), "--exporter", str(exe), "--jobs", "3",
                 "--toolchain-libdir", str(tc)],
                capture_output=True, text=True, check=False)
            env = json.loads(proc.stdout)
            self.assertEqual(env["payload"]["exported"], 3, proc.stdout)
            conn = sqlite3.connect(db)
            rows = conn.execute(
                "SELECT shard, shard_sha256, shard_bytes, receipt_file, receipt_sha256, "
                "receipt_bytes, receipt_json FROM export_job WHERE state='done'").fetchall()
            conn.close()
            self.assertEqual(len(rows), 3)
            for shard, digest, size, rfile, rdigest, rsize, rjson in rows:
                data = (base / "out" / shard).read_bytes()
                self.assertEqual(hashlib.sha256(data).hexdigest(), digest)
                self.assertEqual(len(data), size)
                rdata = (base / "out" / rfile).read_bytes()
                self.assertEqual(hashlib.sha256(rdata).hexdigest(), rdigest)
                self.assertEqual(len(rdata), rsize)
                self.assertEqual(rdata.decode().strip(), rjson)


@unittest.skipIf(os.name == "nt", "POSIX paths")
class PreservedReceiptValidates(unittest.TestCase):
    """F04: the receipt the pool keeps is the exporter's own, complete
    enough for `validate_receipt` to run on it without reconstruction."""

    def test_live_export_receipts_pass_the_downstream_validator(self):
        from aleph_ir.infrastructure.export_provenance import validate_receipt
        binary = _binary()
        env = _lean_env()
        if not EXPORTER.is_file() or not OLEAN_ROOT.is_dir() or not _lean_available(env):
            self.skipTest("native exporter, its .olean tree or lean not available")
        built = sorted((OLEAN_ROOT / "Aleph").glob("0.0.0.0.*.olean"))
        if len(built) < 3:
            # Build products, not shipped fixtures: name the command, never pass.
            self.skipTest(
                f"only {len(built)} Aleph.0.0.0.0.* .olean built; run "
                "`lake build Aleph.«0.0.0.0.0.MinusOne» Aleph.«0.0.0.0.1.Mark» "
                "Aleph.«0.0.0.0.2.Relation»` in fm/lean")
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            db = base / "sync.db"
            _sync(binary, ALEPH, db, FM_LEAN)
            proc = subprocess.run(
                [str(binary), "export-pool", "--sync-db", str(db), "--olean-root",
                 str(OLEAN_ROOT), "--out", str(base / "out"), "--exporter", str(EXPORTER),
                 "--jobs", "4", "--prefix", "0.0.0.0."],
                capture_output=True, text=True, check=False, env=env)
            payload = json.loads(proc.stdout)["payload"]
            self.assertGreaterEqual(payload["exported"], 3, proc.stdout)
            conn = sqlite3.connect(db)
            rows = conn.execute(
                "SELECT path, module, receipt_json, receipt_file FROM export_job "
                "WHERE state='done'").fetchall()
            conn.close()
            self.assertEqual(len(rows), payload["exported"])
            for path, module, rjson, rfile in rows:
                receipt = json.loads(rjson)
                olean = OLEAN_ROOT / "Aleph" / (path[: -len(".lean")] + ".olean")
                check = validate_receipt(receipt, module=module, artifact=str(olean))
                self.assertTrue(check.ok, f"{path}: {check.problems}")
                kept = json.loads((base / "out" / rfile).read_text(encoding="utf-8"))
                self.assertEqual(kept, receipt)
                # The validator really reads it: another module is refused.
                self.assertFalse(validate_receipt(receipt, module="Aleph.Other",
                                                  artifact=str(olean)).ok)


if __name__ == "__main__":
    unittest.main()
