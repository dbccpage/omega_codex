import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import subprocess

from aleph_ir import declaration_audit as audit


class Recovery(TestCase):
    def test_bad_scope(self):
        for data in ([], [{"module": "Other", "declarations": []}],
                     [{"module": "X", "declarations": []}] * 2):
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
            with patch("subprocess.run", side_effect=[subprocess.TimeoutExpired(["lean"], 1),
                                                       subprocess.CompletedProcess([], 0)]):
                result = audit._build_sources(audit.discover(root), root, "lean", root, {}, 1)
            self.assertEqual(result["«A.B»"]["status"], "build_failed")
            self.assertEqual(result["Z"]["status"], "built")
