"""Phase 02: Windows and POSIX path semantics, exporter discovery (pure).

AuthorityEffect: None.

String-level checks only: these tests do not run anything on Windows, and
passing them is not evidence of live Windows execution.
"""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.domain import export_paths as ep  # noqa: E402
from aleph_ir.infrastructure import export_ir_exe as ex  # noqa: E402


class PathSemantics(unittest.TestCase):
    def test_separators_and_drive(self):
        self.assertEqual(ep.normalize_path(r"C:\Users\a b\lib\Aleph\X.olean"), "c:/Users/a b/lib/Aleph/X.olean")
        self.assertEqual(ep.normalize_path("c:/Users//a b/./lib"), "c:/Users/a b/lib")
        self.assertEqual(ep.normalize_path(r"\\server\share\x.olean"), "//server/share/x.olean")
        self.assertEqual(ep.normalize_path("/home/u/lib/X.olean"), "/home/u/lib/X.olean")
        self.assertTrue(ep.same_artifact_path(r"C:\a\B.olean", "c:/a/B.olean"))
        self.assertFalse(ep.same_artifact_path("/a/B.olean", "/a/b.olean"))  # case-sensitive

    def test_absolute(self):
        self.assertTrue(ep.is_absolute(r"D:\x"))
        self.assertTrue(ep.is_absolute("/x"))
        self.assertTrue(ep.is_absolute(r"\\srv\s"))
        self.assertFalse(ep.is_absolute(r"lib\x.olean"))

    def test_module_paths(self):
        self.assertEqual(ep.olean_relpath("Aleph.«0.0.0.0.1.Mark»"), "Aleph/0.0.0.0.1.Mark.olean")
        self.assertEqual(ep.olean_relpath("A.B.C"), "A/B/C.olean")
        self.assertEqual(ep.module_from_olean_path(r"C:\r\lib\A\B\C.olean", r"C:\r\lib"), "A.B.C")
        self.assertEqual(
            ep.module_from_olean_path(r"C:\my repo\lib\Aleph\0.0.0.0.1.Mark.olean", "c:/my repo/lib"),
            "Aleph.«0.0.0.0.1.Mark»")
        self.assertEqual(ep.lib_root_of(r"C:\r\lib\A\B\C.olean", "A.B.C"), "c:/r/lib")
        self.assertEqual(ep.lib_root_of("/r/lib/A/B/C.olean", "A.B.C"), "/r/lib")

    def test_refusals(self):
        with self.assertRaises(ValueError):
            ep.module_from_olean_path("/r/other/A.olean", "/r/lib")
        with self.assertRaises(ValueError):
            ep.module_from_olean_path("/r/lib/A.ilean", "/r/lib")
        with self.assertRaises(ValueError):
            ep.lib_root_of("/r/lib/A/B/D.olean", "A.B.C")


class ExporterDiscovery(unittest.TestCase):
    def test_exe_filename(self):
        self.assertEqual(ex.exe_filename("nt"), "aleph-export-ir.exe")
        self.assertEqual(ex.exe_filename("posix"), "aleph-export-ir")
        self.assertEqual(ex.default_exe_path(Path("/f"), "nt"),
                         Path("/f/.lake/build/bin/aleph-export-ir.exe"))

    def test_override_must_exist(self):
        with self.assertRaises(ex.ExporterUnavailable):
            ex.locate_native_exporter({ex.ENV_BIN: "/no/such/aleph-export-ir"})

    def test_missing_build_is_refused_not_replaced(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaises(ex.ExporterUnavailable):
                ex.locate_native_exporter({}, fm_lean=Path(d))

    def test_override_and_spaces(self):
        with tempfile.TemporaryDirectory() as d:
            exe = Path(d) / "dir with space" / "aleph-export-ir"
            exe.parent.mkdir()
            exe.write_bytes(b"x")
            self.assertEqual(ex.locate_native_exporter({ex.ENV_BIN: str(exe)}), exe)
            self.assertEqual(ex.exporter_command(environ={ex.ENV_BIN: str(exe)}), [str(exe)])
            self.assertEqual(ex.exporter_identity([str(exe)])["mode"], "native")

    def test_interpreted_and_foreign_toolchain(self):
        cmd = ex.exporter_command(interpreted=True, lean_bin="/opt/lean/bin/lean")
        self.assertEqual(cmd, ["/opt/lean/bin/lean", "--run", str(ex.EXPORT_IR_LEAN)])
        self.assertEqual(ex.exporter_identity(cmd)["mode"], "interpreted")
        foreign = ex.exporter_command(toolchain="leanprover/lean4:v4.0.0")
        self.assertEqual(foreign[:4], ["elan", "run", "leanprover/lean4:v4.0.0", "lean"])

    def test_provenance_without_sha256_refused(self):
        self.assertTrue(ex.provenance_problems({"provenance": {"hash_alg": "fnv-1a-64"}}))
        self.assertTrue(ex.provenance_problems({}))


if __name__ == "__main__":
    unittest.main()
