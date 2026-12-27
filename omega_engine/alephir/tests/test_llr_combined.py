"""Public API and relocation checks for the shared LLR harness."""
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir.use_cases import llr
from llr import compiler_audit, reference_sweep
from llr.differential_check import CHECKER, ROOT, driver_source
from llr.import_audit import ENTRY, audit_root


class TestLlrCombined(unittest.TestCase):
    def test_harness_present(self):
        for name in ("README.md", "reference_sweep.py", "differential_check.py",
                     "canonical_check.py", "compiler_audit.py", "import_audit.py",
                     "canonical_counterexamples.json"):
            self.assertTrue((llr.LLR_DIR / name).is_file(), name)
        self.assertEqual(llr.LLR_DIR / "reference_sweep.py",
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
