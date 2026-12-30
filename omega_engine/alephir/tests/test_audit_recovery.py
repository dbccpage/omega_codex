from contextlib import closing
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from aleph_ir.infrastructure import declaration_audit as audit


class Recovery(TestCase):
    def test_bad_scope(self):
        for data in (
            [],
            [{"module": "Other", "declarations": []}],
            [{"module": "X", "declarations": []}] * 2,
        ):
            with self.assertRaises(ValueError):
                audit.validate_probe("graph", ["X"], data)

    def test_old_success_replaced(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "report"
            out.write_text('{"status":"complete"}')
            with self.assertRaises(ValueError):
                audit.audit(Path(tmp), out, lean="lean", lake="lake", dependency_path=None, timeout=1)
            self.assertEqual(json.loads(out.read_text())["status"], "incomplete")

    def test_timeout_is_local(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for stem in ("A.B", "Z"):
                (root / (stem + ".lean")).touch()
            (root / "Z.olean").write_bytes(b"ok")
            with patch(
                "subprocess.run",
                side_effect=[subprocess.TimeoutExpired(["lean"], 1), subprocess.CompletedProcess([], 0)],
            ):
                result = audit._build_sources(audit.discover(root), root, "lean", root, {}, 1)
            self.assertEqual(result["«A.B»"]["status"], "build_failed")
            self.assertEqual(result["Z"]["status"], "built")

    def test_persistent_links_require_exact_artifact_and_scope(self):
        import sqlite3

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            db_path = root / "ir.db"
            artifact = root / "A.olean"
            artifact.write_bytes(b"main")
            digest = audit._artifact_hash(artifact)
            record = {
                "spec": {"version": "Lean", "source_root": tmp},
                "artifact": str(artifact),
                "artifacts": {str(artifact): digest},
            }
            with closing(sqlite3.connect(db_path)) as db, db:
                db.executescript("""
                    CREATE TABLE current_job(module,source,stage,status,result);
                    CREATE TABLE current_declaration(id,module,name);
                    INSERT INTO current_declaration VALUES(1,'A','first');
                """)
                db.execute(
                    "INSERT INTO current_job VALUES('A','src','INDEX','done',?)", (json.dumps(record),)
                )
            source = {
                "module": "A",
                "sha256": "src",
                "category": "live",
                "status": "built",
                "artifact_sha256": digest,
            }
            group = {
                "name": "live",
                "graph": {
                    "status": "complete",
                    "result": [{"module": "A", "declarations": [{"name": "first"}]}],
                },
            }
            report = {"sources": [source], "groups": [group], "source_root": tmp, "lean_version": "Lean"}
            self.assertEqual(audit.persist_audit(db_path, report), 1)
            self.assertEqual(audit.persist_audit(db_path, report), 1)
            self.assertEqual(audit.persist_audit(db_path, dict(report, lean_version="other")), 0)
            self.assertEqual(audit.persist_audit(db_path, dict(report, source_root="other")), 0)
            (root / "A.olean.private").write_bytes(b"changed")
            self.assertEqual(audit.persist_audit(db_path, dict(report, run=2)), 0)
