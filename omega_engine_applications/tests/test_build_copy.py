"""Check that a copy build leaves the source alone and reports what it built."""

import contextlib
import hashlib
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from omega_engine_applications.omega_codex_apps.codex_papers.controllers.codex_cli import main
from omega_engine_applications.omega_codex_apps.codex_papers.domain.rules.ports import PaperRulesUnavailableError

RELEASE_TOOL = Path(__file__).resolve().parents[1] / "omega_codex_apps/codex_papers/kits/paper_template/tools/rebuild_release.py"
RUN = "omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_edition.rebuild._run"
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
        self.age_source()

    def age_source(self):
        """Date the source in the past, as a real package is, so a write in the copy is visible."""
        for path in self.paper.rglob("*"):
            if path.is_file() and not path.is_symlink():
                os.utime(path, (1_700_000_000, 1_700_000_000))

    def make_releasable(self):
        """A TeX-only package with the real release tool and its generated files."""
        (self.paper / "SHA256SUMS").unlink()
        (self.paper / "paper.tex").write_text("\\documentclass{article}\n", encoding="utf-8")
        (self.paper / "paper.pdf").write_bytes(b"%PDF fixture")
        (self.paper / "tools").mkdir()
        shutil.copyfile(RELEASE_TOOL, self.paper / "tools/rebuild_release.py")
        names = ("paper.md", "paper.tex", "paper.pdf", "tools/rebuild_release.py")
        (self.paper / "MANIFEST.sha256").write_text("".join(
            f"{hashlib.sha256((self.paper / name).read_bytes()).hexdigest()}  {name}\n" for name in names), encoding="utf-8")

    def tex_run(self, log="Output written on paper.pdf\n"):
        """Stand in for XeLaTeX and pdftotext with fixed output; run every other command for real."""
        def run(cmd, cwd, timeout=0):
            if cmd[0] == "xelatex":
                output = Path(next(a.split("=", 1)[1] for a in cmd if a.startswith("-output-directory=")))
                (output / "paper.pdf").write_bytes(b"%PDF fixture")
                (output / "paper.log").write_text(log, encoding="utf-8")
                return 0, "", ""
            if cmd[0] == "pdftotext":
                return 0, "text", ""
            self.assertEqual(cmd[0], sys.executable)
            return real_run(cmd, cwd, timeout or 60)

        from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_edition import rebuild
        real_run = rebuild._run
        return patch(RUN, side_effect=run)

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

    def test_a_package_with_a_release_zip_builds_under_another_name(self):
        self.make_releasable()
        (self.paper / "paper_2026-01-02.zip").write_bytes(b"earlier release")
        before = {p.name: p.read_bytes() for p in self.paper.iterdir() if p.is_file()}
        with self.tex_run():
            status, stdout, _ = self.run_cli(self.root / "build")
        receipt = json.loads(stdout)
        self.assertEqual((status, receipt["errors"]), (0, []))
        self.assertEqual(receipt["release_zips_left_out"], ["paper_2026-01-02.zip"])
        archives = [p.name for p in (self.root / "build").glob("*.zip")]
        self.assertEqual(len(archives), 1)
        self.assertRegex(archives[0], r"^build_\d{4}-\d{2}-\d{2}\.zip$")
        self.assertIn(archives[0], receipt["sha256_of_built_root_files"])
        self.assertEqual({p.name: p.read_bytes() for p in self.paper.iterdir() if p.is_file()}, before)

    def test_other_root_zips_are_copied_so_the_release_tool_can_judge_them(self):
        (self.paper / "data.zip").write_bytes(b"data")
        with patch(REBUILD, return_value={"success": True, "steps": [], "errors": []}):
            _, stdout, _ = self.run_cli(self.root / "build")
        self.assertEqual(json.loads(stdout)["release_zips_left_out"], [])
        self.assertTrue((self.root / "build/data.zip").is_file())

    def test_a_rebuild_to_the_same_bytes_still_lists_its_hashes(self):
        self.make_releasable()
        with self.tex_run():
            self.assertEqual(self.run_cli(self.root / "first/paper")[0], 0)
            self.paper = self.root / "first/paper"
            self.age_source()
            status, stdout, _ = self.run_cli(self.root / "second/paper")
        receipt = json.loads(stdout)
        built = receipt["sha256_of_built_root_files"]
        self.assertEqual(status, 0)
        self.assertEqual({name.split("_")[0] for name in built}, {"MANIFEST.sha256", "SHA256SUMS", "paper.pdf", "paper"})
        self.assertEqual(receipt["built_files_identical_to_source"], sorted(built))
        for name, digest in built.items():
            self.assertEqual(hashlib.sha256((self.root / "second/paper" / name).read_bytes()).hexdigest(), digest)

    def test_links_that_leave_the_copy_are_refused_before_the_build(self):
        outside = self.root / "outside.tex"
        outside.write_text("outside\n", encoding="utf-8")
        for destination in (self.paper / "paper.md", outside, Path("../paper/paper.md"), Path("../outside.tex"), Path("paper.tex")):
            with self.subTest(destination=destination):
                link = self.paper / "paper.tex"
                link.symlink_to(destination)
                before = self.source_bytes() if destination != Path("paper.tex") else None
                with patch(REBUILD) as rebuild:
                    status, stdout, errors = self.run_cli(self.root / "build")
                self.assertEqual((status, stdout), (1, ""))
                self.assertIn("Links must stay inside the paper package; replace these with files: paper.tex", errors)
                rebuild.assert_not_called()
                self.assertFalse((self.root / "build").exists())
                if before is not None:
                    self.assertEqual(self.source_bytes(), before)
                link.unlink()

    def test_a_link_to_an_outside_directory_is_refused(self):
        (self.root / "shared").mkdir()
        (self.paper / "figures").symlink_to(self.root / "shared", target_is_directory=True)
        status, _, errors = self.run_cli(self.root / "build")
        self.assertEqual(status, 1)
        self.assertIn("figures", errors)
        self.assertTrue((self.root / "shared").is_dir())

    def test_a_link_inside_the_package_writes_only_to_the_copy(self):
        (self.paper / "tex").mkdir()
        (self.paper / "tex/body.tex").write_text("old\n", encoding="utf-8")
        (self.paper / "paper.tex").symlink_to("tex/body.tex")

        def rebuild(target, verbose=False):
            (target / "paper.tex").write_text("new\n", encoding="utf-8")
            return {"success": True, "steps": [], "errors": []}

        with patch(REBUILD, side_effect=rebuild):
            self.assertEqual(self.run_cli(self.root / "build")[0], 0)
        self.assertEqual((self.paper / "tex/body.tex").read_text(encoding="utf-8"), "old\n")
        self.assertEqual((self.root / "build/tex/body.tex").read_text(encoding="utf-8"), "new\n")

    def test_tex_only_builds_need_no_native_host(self):
        self.make_releasable()
        with patch.dict(os.environ), self.tex_run():
            os.environ.pop("OMEGA_SYMBOL_GAME_HOST", None)
            status, stdout, _ = self.run_cli(self.root / "build")
        self.assertEqual(status, 0)
        self.assertTrue(json.loads(stdout)["success"])

    def test_dropped_characters_fail_the_build_without_a_native_host(self):
        self.make_releasable()
        log = "Missing character: There is no \u2085 (U+2085) in font lmroman10-regular!\n"
        with patch.dict(os.environ), self.tex_run(log):
            os.environ.pop("OMEGA_SYMBOL_GAME_HOST", None)
            status, stdout, _ = self.run_cli(self.root / "build")
        receipt = json.loads(stdout)
        self.assertEqual(status, 1)
        self.assertIn("TeX log reports missing glyphs", receipt["errors"][0])
        self.assertIn("\u2085", receipt["errors"][0])
        self.assertEqual(receipt["sha256_of_built_root_files"], {})

    def test_an_interrupted_rebuild_still_prints_a_receipt(self):
        for error in (PaperRulesUnavailableError("PAPER_RULES_HOST_UNAVAILABLE", "no host"), OSError("disk")):
            with self.subTest(error=error), patch(REBUILD, side_effect=error):
                status, stdout, _ = self.run_cli(self.root / type(error).__name__)
                receipt = json.loads(stdout)
                self.assertEqual(status, 1)
                self.assertFalse(receipt["success"])
                self.assertIn(str(error), receipt["errors"][0])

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
