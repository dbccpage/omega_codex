"""Public API and relocation checks for the shared LLR harness."""
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir.use_cases import llr
from aleph_ir.domain import llr_oracle as reference_sweep
from aleph_ir.infrastructure import llr_compiler_audit as compiler_audit
from aleph_ir.infrastructure.llr_differential import CHECKER, ROOT, driver_source
from aleph_ir.infrastructure.lean_source_repository import ENTRY, audit_root


class TestLlrCombined(unittest.TestCase):
    def test_harness_present(self):
        # Canonical locations after the 2026-12-26 rebuild (ledgered):
        # the old llr/ tree is gone; each harness file has one owner.
        aleph_ir = Path(reference_sweep.__file__).resolve().parent.parent
        for rel in ("domain/llr_oracle.py", "infrastructure/llr_differential.py",
                    "entrypoints/llr_canonical_check.py",
                    "infrastructure/llr_compiler_audit.py",
                    "infrastructure/lean_source_repository.py"):
            self.assertTrue((aleph_ir / rel).is_file(), rel)
        self.assertEqual(llr.ORACLE_MODULE,
                         Path(reference_sweep.__file__).resolve())

    def test_reference_oracle(self):
        rs = llr.reference_sweep()
        self.assertIs(rs, reference_sweep)
        self.assertEqual(rs.decode(*rs.canonical([7, 9, 7])), [7, 9, 7])
        self.assertFalse(rs.conflicting([(5, 7), (4, 7), (5, 7)]))
        self.assertTrue(rs.conflicting([(5, 7), (5, 8)]))

    def test_import_audit_default_root(self):
        self.assertEqual(Path(audit_root([])), ROOT)
        self.assertEqual(Path(audit_root(["."])), Path.cwd())
        self.assertTrue((ROOT / ENTRY).is_file())

    def test_compiler_paths_relative_to_lake_cwd(self):
        with patch.object(subprocess, "check_output", return_value=ENTRY + "\n") as run:
            self.assertEqual(compiler_audit.lake_paths("--src-deps"), [ROOT / ENTRY])
            self.assertEqual(run.call_args.kwargs["cwd"], ROOT)
        self.assertTrue(CHECKER.is_file())
        self.assertIn("def main", driver_source())


if __name__ == "__main__":
    unittest.main()
