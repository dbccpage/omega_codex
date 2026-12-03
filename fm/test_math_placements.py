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

    def test_placement_and_declared_solution(self):
        row, = placements.audit(self.math)
        self.assertEqual(row.solution_module_or_source_anchor, "analysis/example/Main.lean")
        self.assertEqual(row.current_source, "ComparatorChallenges/Example.lean")
        self.solution.unlink()
        with self.assertRaisesRegex(ValueError, "missing local solution"):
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

    def test_changed_source_and_unreviewed_root(self):
        (self.math / "Unsorted.lean").touch()
        with self.assertRaisesRegex(ValueError, "Unexpected math root inventory"):
            placements.audit(self.math)
        self.challenge.write_text("theorem replacement : True := by sorry\n")
        with self.assertRaisesRegex(ValueError, "differs from the pinned comparator"):
            placements.audit(self.math)


class CatalogTests(unittest.TestCase):
    def test_pinned_catalog_rejects_a_different_solution(self):
        snapshot = placements.MATH / "placement/openai_comparators.json.gz"
        entries = json.loads(gzip.decompress(snapshot.read_bytes()))
        entries["MUBSix.json"][1] = entries["MUBSix.json"][1].replace("MutuallyUnbiased", "Other")
        with tempfile.TemporaryDirectory() as tmp:
            altered = Path(tmp) / "altered.gz"
            altered.write_bytes(gzip.compress(json.dumps(entries).encode()))
            with self.assertRaisesRegex(ValueError, "pinned upstream Git tree"):
                placements.comparator_catalog(altered)
