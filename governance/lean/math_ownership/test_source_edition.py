import hashlib
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from source_edition import export
from source_taxonomy import current_owner, proposed_home


class SourceEditionTests(unittest.TestCase):
    def test_transfer_requires_one_path_and_the_original_body(self):
        old, home = "lean4/A/Core.lean", "fm/lean/Math/A/Core.lean"
        moves = {old: home}
        self.assertEqual(current_owner(old, "original", {home: "original"}, moves), home)
        for files in ({home: "different"}, {}, {old: "original", home: "original"}):
            with self.subTest(files=files), self.assertRaises(ValueError):
                current_owner(old, "original", files, moves)

    def test_distinct_equal_basenames_keep_separate_sources(self):
        review = {"disposition": "extract_math", "canonical_path": "lean4/A/Core.lean"}
        for source in ("lean4/A/Core.lean", "lean4/B/Core.lean"):
            owner, _ = proposed_home(source, source, "digest", {"digest": []}, review)
            self.assertEqual(owner, "fm/lean/" + source.removeprefix("lean4/"))

    def test_export_verifies_the_historical_blob_before_installing(self):
        old = "lean4/Example/A.lean"
        data = b"def a := 1\n"
        oid = hashlib.sha1(b"blob 11\0" + data).hexdigest()
        rows = {old: {"current_home": "fm/lean/Math/A.lean", "current_blob": oid}}
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "copy"
            with patch("source_edition.tree", return_value=[(old, "100644", "blob", oid)]):
                with patch("source_edition.pinned_blobs", return_value=[(rows[old]["current_home"], b"changed")]):
                    with self.assertRaisesRegex(ValueError, "content mismatch"):
                        export("revision", rows, "lean4/Example", dest)
                    self.assertFalse(dest.exists())
                with patch("source_edition.pinned_blobs", return_value=[(rows[old]["current_home"], data)]):
                    self.assertEqual(export("revision", rows, "lean4/Example", dest), 1)
                    self.assertEqual((dest / "A.lean").read_bytes(), data)
                with self.assertRaisesRegex(ValueError, "already exists"):
                    export("revision", rows, "lean4/Example", dest)

    def test_export_rejects_paths_outside_the_cohort(self):
        for invalid in ("lean4/../fm", "/lean4", ".", "fm/lean", "lean4//Example"):
            with self.subTest(prefix=invalid), self.assertRaises(ValueError):
                export("revision", {}, invalid, Path("unused"))


if __name__ == "__main__":
    unittest.main()
