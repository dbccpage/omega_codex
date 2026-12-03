"""Regressions for source credits whose first quoted line is insufficient."""

from contextlib import redirect_stdout
from hashlib import sha1
from io import StringIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import audit_lean_licenses as audit


class LicenseSourceCustodyTests(unittest.TestCase):
    def test_retained_notice_must_exist_at_its_registered_path(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            lean = root / "fm" / "lean"
            licenses = lean / "licenses"
            provider = licenses / "fixture"
            provider.mkdir(parents=True)
            notice = provider / "LICENSE"
            text = b"Fixture terms\n"
            notice.write_bytes(text)
            row = {"retained_file": "fixture/LICENSE", "pinned_source": "fixture",
                   "git_blob": sha1(f"blob {len(text)}\0".encode() + text).hexdigest()}
            tables = {"upstream_notices.tsv": [row], "source_notices.tsv": [], "patch_headers.tsv": []}
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            with (patch.object(audit, "LEAN", lean), patch.object(audit, "LICENSES", licenses),
                  patch.object(audit, "rows", side_effect=tables.__getitem__),
                  redirect_stdout(StringIO())):
                audit.verify()
                other = root / "fixture-provider"
                provider.rename(other)
                try:
                    provider.symlink_to(other, target_is_directory=True)
                except OSError as error:
                    if getattr(error, "winerror", None) == 1314:
                        self.skipTest("This Windows session cannot create symlinks")
                    raise
                with self.assertRaisesRegex(ValueError, "regular retained notice"):
                    audit.verify()
                provider.unlink()
                provider.mkdir()
                notice.symlink_to(other / "LICENSE")
                with self.assertRaisesRegex(ValueError, "regular retained notice"):
                    audit.verify()

    def test_sparse_source_must_be_absent_before_using_the_index(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            lean = root / "fm" / "lean"
            license_dir = lean / "licenses"
            provider = license_dir / "fixture"
            provider.mkdir(parents=True)
            (provider / "README.md").write_text("Fixture", encoding="utf-8")
            source = lean / "Example.lean"
            source.write_bytes(b"-- Fixture author\n")
            for args in (["init", "-q"], ["add", "fm/lean/Example.lean"],
                         ["update-index", "--skip-worktree", "fm/lean/Example.lean"]):
                subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)
            row = {"provider": "fixture", "source_relative_to_fm_lean": "Example.lean",
                   "notice_line": "1", "notice_excerpt": "-- Fixture author"}
            def fixture_rows(table):
                return [row] if table == "source_notices.tsv" else []

            source.unlink()
            with (patch.object(audit, "LEAN", lean), patch.object(audit, "LICENSES", license_dir),
                  patch.object(audit, "rows", side_effect=fixture_rows), redirect_stdout(StringIO())):
                audit.verify()
                source.mkdir()
                with self.assertRaisesRegex(ValueError, "regular credited source"):
                    audit.verify()

    def test_second_author_line_is_evidence(self):
        source = "math/algebraic_geometry/abelian_moduli/hilbert_construction/projective/ResolutionBasic.lean"
        row, = (row for row in audit.rows("source_notices.tsv")
                if row["source_relative_to_fm_lean"] == source)
        lines = [
            b"/-",
            b"Copyright (c) 2021 Kim Morrison. All rights reserved.",
            b"Released under Apache 2.0 license as described in the file LICENSE.",
            "Authors: Kim Morrison, Joël Riou".encode(),
        ]
        audit.check_source_passage(row, lines)
        lines[3] = b"Authors: Kim Morrison"
        with self.assertRaisesRegex(ValueError, "ResolutionBasic.*passage has changed"):
            audit.check_source_passage(row, lines)

    def check_table_edits(self, table, *replacements):
        data = (audit.LICENSES / table).read_bytes()
        changed = data
        for before, after in replacements:
            self.assertIn(before, changed)
            changed = changed.replace(before, after, 1)
        with TemporaryDirectory() as temp:
            path = Path(temp) / table
            with patch.object(audit, "LICENSES", path.parent):
                path.write_bytes(data)
                self.assertTrue(audit.rows(table))
                path.write_bytes(changed)
                with self.assertRaisesRegex(ValueError, table):
                    audit.rows(table)

    def test_existing_provider_swap(self):
        self.check_table_edits(
            "source_notices.tsv",
            (b"google\tmath/ZetaBounds.lean\t", b"oai\tmath/ZetaBounds.lean\t"),
            (b"oai\tTwoSidedCorrection.lean\t", b"google\tTwoSidedCorrection.lean\t"),
        )

    def test_altered_notice_locator_with_the_same_blob(self):
        self.check_table_edits(
            "upstream_notices.tsv",
            (
                b"https://github.com/anthropics/formal-math/blob/"
                b"16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/LICENSE",
                b"https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/LICENSE",
            ),
        )

    def test_edited_credit_label_with_intact_source(self):
        self.check_table_edits(
            "source_notices.tsv",
            (b"Thomas Hubert and AlphaProof (collaboration credit)", b"An unrelated collaborator"),
        )

    def test_patch_passage_scope(self):
        self.check_table_edits(
            "patch_headers.tsv",
            (b"Formal Conjectures: CayleyBall, GrowthFunction, HasPolynomialGrowth",
             b"Formal Conjectures: the entire file"),
        )


if __name__ == "__main__":
    unittest.main()
