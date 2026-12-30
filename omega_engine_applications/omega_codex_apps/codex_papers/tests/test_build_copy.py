"""Check that a copy build leaves the source alone and reports only what it built."""

import contextlib
import hashlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from omega_engine_applications.omega_codex_apps.codex_papers.controllers.codex_cli import main

REBUILD = "omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_edition.build_copy.rebuild_package"


class BuildCopyTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="codex-copy-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.paper = self.root / "paper"
        self.paper.mkdir()
        (self.paper / "paper.md").write_text("# Fixture\n", encoding="utf-8")
        (self.paper / "SHA256SUMS").write_text("historical\n", encoding="utf-8")

    def run_cli(self, target):
        output, errors = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(errors):
            status = main(["edition", "build-copy", "--paper-path", str(self.paper), "--build-dir", str(target)])
        return status, output.getvalue(), errors.getvalue()

    def source_bytes(self):
        return {p.name: p.read_bytes() for p in self.paper.iterdir()}

    def test_built_files_are_hashed_and_the_source_is_unchanged(self):
        def rebuild(target, verbose=False):
            (target / "paper.pdf").write_bytes(b"pdf")
            (target / "SHA256SUMS").write_text("fresh\n", encoding="utf-8")
            return {"success": True, "steps": [], "errors": []}

        before = self.source_bytes()
        with patch(REBUILD, side_effect=rebuild):
            status, stdout, _ = self.run_cli(self.root / "build")
        receipt = json.loads(stdout)
        self.assertEqual(status, 0)
        self.assertEqual(set(receipt["sha256_of_built_root_files"]), {"paper.pdf", "SHA256SUMS"})
        self.assertEqual(receipt["sha256_of_built_root_files"]["paper.pdf"], hashlib.sha256(b"pdf").hexdigest())
        self.assertEqual(self.source_bytes(), before)

    def test_a_failed_rebuild_is_reported_as_a_failure(self):
        before = self.source_bytes()
        status, stdout, _ = self.run_cli(self.root / "build")
        receipt = json.loads(stdout)
        self.assertEqual(status, 1)
        self.assertFalse(receipt["success"])
        self.assertIn("Missing TeX source", " ".join(receipt["errors"]))
        self.assertEqual(self.source_bytes(), before)

    def test_existing_or_nested_build_directories_are_refused(self):
        existing = self.root / "existing"
        existing.mkdir()
        for target, message in ((existing, "Choose a new build directory"), (self.paper / "build", "outside the paper package")):
            status, _, errors = self.run_cli(target)
            self.assertEqual(status, 1)
            self.assertIn(message, errors)
        self.assertFalse((self.paper / "build").exists())


if __name__ == "__main__":
    unittest.main()
