"""Controls for the math placement gate on a small Git checkout."""
import gzip
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import audit_math_placements as placements


class PlacementTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.math = Path(self.temp.name)
        for directory in ["ComparatorChallenges", "analysis/example", "placement"]:
            (self.math / directory).mkdir(parents=True)
        self.challenge = self.math / "ComparatorChallenges/Example.lean"
        self.challenge.write_bytes(b"theorem statement : True := by sorry\r\n")
        self.solution = self.math / "analysis/example/Main.lean"
        self.solution.write_text("theorem statement : True := by trivial\n")
        (self.math / "lakefile.lean").touch()
        (self.math / "directory_moves.tsv").write_text(
            "kind\told_path\tnew_path\tnote\ndirectory\tAnalysis/Example\tanalysis/example\t\n")
        (self.math / "placement/decisions.tsv").write_text(
            "file\tdecision\towner_or_candidate\trelated_topic\tsource_anchor\nExample.lean\tplace\t\t\t\n")
        for command in [["git", "init", "-q"], ["git", "add", "."]]:
            subprocess.run(command, cwd=self.math, check=True)
        digest = placements.git_id(self.challenge.read_bytes().replace(b"\r\n", b"\n"))
        catalog = {"Example.lean": ("OAI.Analysis.Example.Main", digest, ["statement"])}
        replacement = patch.object(placements, "comparator_catalog", return_value=catalog)
        replacement.start()
        self.addCleanup(replacement.stop)
        self.owners = {"OAI.Analysis.Example.Main": (
            "analysis/example/Main.lean", placements.git_id(self.solution.read_bytes()),
            placements.git_id(self.solution.read_bytes().replace(b"\r\n", b"\n")),
        )}
        owners = patch.object(placements, "reviewed_solutions", return_value=self.owners)
        owners.start()
        self.addCleanup(owners.stop)

    def test_placement_and_declared_solution(self):
        row, = placements.audit(self.math)
        self.assertEqual(row.solution_module_or_source_anchor, "analysis/example/Main.lean")
        self.assertEqual(row.current_source, "ComparatorChallenges/Example.lean")
        self.solution.unlink()
        with self.assertRaisesRegex(ValueError, "missing local solution"):
            placements.audit(self.math)

    def test_local_directory_map_cannot_assign_another_owner(self):
        other = self.math / "analysis/elsewhere/Main.lean"
        other.parent.mkdir()
        other.write_bytes(b"theorem unrelated : True := True.intro\n")
        mapping = self.math / "directory_moves.tsv"
        mapping.write_bytes(mapping.read_bytes().replace(b"analysis/example", b"analysis/elsewhere"))
        with self.assertRaisesRegex(ValueError, "expected reviewed solution analysis/example/Main.lean"):
            placements.audit(self.math)

    def test_exchanging_two_configured_solution_sources_fails(self):
        other = self.math / "analysis/other/Main.lean"
        other.parent.mkdir()
        original = self.solution.read_bytes()
        second = b"theorem another : True := True.intro\n"
        other.write_bytes(second)
        challenge = self.math / "Another.lean"
        challenge.write_bytes(b"theorem another : True := by sorry\n")
        with (self.math / "directory_moves.tsv").open("a") as stream:
            stream.write("directory\tAnalysis/Other\tanalysis/other\t\n")
        module = "OAI.Analysis.Other.Main"
        current = placements.comparator_catalog(self.math)
        current[challenge.name] = (module, placements.git_id(challenge.read_bytes()), ["another"])
        self.owners[module] = ("analysis/other/Main.lean", placements.git_id(second), placements.git_id(second))
        self.assertEqual(len(placements.audit(self.math)), 2)
        self.solution.write_bytes(second)
        other.write_bytes(original)
        with self.assertRaisesRegex(ValueError, "solution source differs from the reviewed translation"):
            placements.audit(self.math)

    def test_owner_accepts_crlf_or_sparse_index_bytes(self):
        self.solution.write_bytes(self.solution.read_bytes().replace(b"\r\n", b"\n").replace(b"\n", b"\r\n"))
        self.assertEqual(len(placements.audit(self.math)), 1)
        subprocess.run(["git", "update-index", "--skip-worktree", "analysis/example/Main.lean"],
                       cwd=self.math, check=True)
        self.solution.unlink()
        self.assertEqual(len(placements.audit(self.math)), 1)

    def test_sparse_index_does_not_hide_an_owner_directory(self):
        subprocess.run(["git", "update-index", "--skip-worktree", "analysis/example/Main.lean"],
                       cwd=self.math, check=True)
        self.solution.unlink()
        self.solution.mkdir()
        with self.assertRaisesRegex(ValueError, "regular Lean source|missing local solution"):
            placements.audit(self.math)

    def test_wrong_folder(self):
        self.challenge.rename(self.math / self.challenge.name)
        with self.assertRaisesRegex(ValueError, "expected a regular source"):
            placements.audit(self.math)

    def test_extra_copy_with_other_line_endings(self):
        (self.math / "analysis/Elsewhere.lean").write_bytes(
            self.challenge.read_bytes().replace(b"\r\n", b"\n"))
        with self.assertRaisesRegex(ValueError, "duplicate source"):
            placements.audit(self.math)

    def test_solution_copy_with_other_line_endings(self):
        subprocess.run(["git", "config", "core.autocrlf", "false"], cwd=self.math, check=True)
        lf = self.solution.read_bytes().replace(b"\r\n", b"\n")
        self.solution.write_bytes(lf)
        owner = "analysis/example/Main.lean"
        self.owners["OAI.Analysis.Example.Main"] = (owner, placements.git_id(lf), placements.git_id(lf))
        subprocess.run(["git", "add", owner], cwd=self.math, check=True)
        copy = "analysis/Elsewhere.lean"
        (self.math / copy).write_bytes(lf.replace(b"\n", b"\r\n"))
        with self.assertRaisesRegex(ValueError, "duplicate solution source.*Elsewhere"):
            placements.audit(self.math)
        subprocess.run(["git", "add", copy], cwd=self.math, check=True)
        with self.assertRaisesRegex(ValueError, "duplicate solution source.*Elsewhere"):
            placements.audit(self.math)
        subprocess.run(["git", "update-index", "--skip-worktree", owner, copy], cwd=self.math, check=True)
        self.solution.unlink()
        (self.math / copy).unlink()
        with self.assertRaisesRegex(ValueError, "duplicate solution source.*Elsewhere"):
            placements.audit(self.math)

    def test_changed_and_untracked_paths_are_relative_to_the_math_directory(self):
        subdir = self.solution.parent
        edited = b"-- edited tracked file\n"
        added = b"-- new untracked file\n"
        self.solution.write_bytes(edited)
        (subdir / "New.lean").write_bytes(added)
        self.assertEqual(placements.source_index(subdir),
                         {"Main.lean": placements.git_id(edited), "New.lean": placements.git_id(added)})
        self.solution.unlink()
        self.assertEqual(placements.source_index(subdir), {"New.lean": placements.git_id(added)})

    def test_changed_source_and_unreviewed_root(self):
        (self.math / "Unsorted.lean").touch()
        with self.assertRaisesRegex(ValueError, "Unexpected math root inventory"):
            placements.audit(self.math)
        self.challenge.write_text("theorem replacement : True := by sorry\n")
        with self.assertRaisesRegex(ValueError, "differs from the pinned comparator"):
            placements.audit(self.math)


class CatalogTests(unittest.TestCase):
    def test_reviewed_owner_table_rejects_a_reassigned_path(self):
        table = (placements.MATH / "placement/solution_owners.tsv").read_bytes()
        original = b"analysis/mutually_unbiased/Main.lean"
        self.assertIn(original, table)
        with tempfile.TemporaryDirectory() as tmp:
            altered = Path(tmp) / "solution_owners.tsv"
            altered.write_bytes(table.replace(original, b"analysis/unrelated/Main.lean", 1))
            with self.assertRaisesRegex(ValueError, "reviewed digest"):
                placements.reviewed_solutions(altered)

    def test_pinned_catalog_rejects_a_different_solution(self):
        snapshot = placements.MATH / "placement/openai_comparators.json.gz"
        entries = json.loads(gzip.decompress(snapshot.read_bytes()))
        entries["MUBSix.json"][1] = entries["MUBSix.json"][1].replace("MutuallyUnbiased", "Other")
        with tempfile.TemporaryDirectory() as tmp:
            altered = Path(tmp) / "altered.gz"
            altered.write_bytes(gzip.compress(json.dumps(entries).encode()))
            with self.assertRaisesRegex(ValueError, "pinned upstream Git tree"):
                placements.comparator_catalog(altered)
