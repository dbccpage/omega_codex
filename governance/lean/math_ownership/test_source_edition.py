import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from source_edition import export
from source_taxonomy import COHORT, GLEASON_AUDIT, current_owner, proposed_home, tfqm_references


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

    def test_imported_citation_requires_original_path_and_audited_source_bytes(self):
        sphere = "lean4/GleasonRealSphere.lean"
        gaussian = "lean4/GleasonGaussianBridge.lean"
        uncited = "lean4/Dependency.lean"
        other, lakefile = "lean4/Other/GleasonRealSphere.lean", "lean4/lakefile.lean"
        exact, changed = b"theorem original : True := trivial\r\n", b"theorem original : True := trivial\n"
        cohort = {sphere: exact, gaussian: changed, uncited: exact, other: exact, lakefile: exact}
        digest = hashlib.sha256(exact).hexdigest()
        audit = {"modules": ["GleasonRealSphere", "GleasonGaussianBridge"], "dependencies": ["Dependency"],
                 "pins": {p: digest for p in (sphere, gaussian, uncited, lakefile)}}
        stage = "FINITE_QM_CORE"
        ledger = [{"id": claim_id, "stage": stage, "full_source_record": json.dumps({
            "lean4": [sphere + "::Gleason.original", gaussian, other, lakefile]})}
            for claim_id in ("TFQ-1056", "TFQ-1058", "TFQ-1059")]
        with patch("source_taxonomy.pinned", return_value=json.dumps(audit)) as read_audit, \
             patch("source_taxonomy.table", return_value=ledger), \
             patch("source_taxonomy.pinned_blobs", side_effect=lambda rev, paths: [(p, cohort[p]) for p in paths]) as read_sources:
            refs, stages = tfqm_references(cohort)
        read_audit.assert_called_once_with(COHORT, GLEASON_AUDIT)
        read_sources.assert_called_once_with(COHORT, {sphere, gaussian, uncited})
        expected = {(row["id"], stage) for row in ledger}
        self.assertEqual(refs[sphere], expected)
        self.assertEqual(stages["TFQ-1059"], {stage})
        self.assertFalse({gaussian, other, uncited, lakefile, "fm/lean/GleasonRealSphere.lean"} & refs.keys())
        self.assertEqual(refs["lean4/Tfqm/GleasonGaussianBridge.lean"], expected)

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
