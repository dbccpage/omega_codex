import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from audit import REVIEW_COLUMNS, REVIEW_INPUT, check_review_evidence, load_reviews, review
from compare_moves import read_checkpoint


class ReviewLedgerTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.header = "\t".join(REVIEW_COLUMNS) + "\n"
        self.row = "\t".join(("lean4/A.lean", "a" * 64, "relocate_math",
                              "fm/lean/math/A.lean", "Finite sum", "lakefile.toml#A")) + "\n"
        (self.root / "reviews.tsv").write_text(self.header + self.row, encoding="utf-8")
        self.subject = self.root / "reviews" / "algebra.tsv"
        self.subject.parent.mkdir()

    def test_combines_distinct_decisions_and_checks_the_reviewed_digest(self):
        initial = load_reviews(self.root)
        self.assertEqual(list(initial), ["lean4/A.lean"])
        self.subject.write_text(self.header + self.row.replace("A.lean", "B.lean"), encoding="utf-8")
        combined = load_reviews(self.root)
        self.assertEqual(combined["lean4/A.lean"], initial["lean4/A.lean"])
        path = "lean4/B.lean"
        self.assertEqual(review(path, "a" * 64, [], combined, {})["status"], "reviewed")
        self.assertEqual(review(path, "b" * 64, [], combined, {})["status"], "stale")

    def test_refuses_duplicate_ownership_across_ledgers(self):
        self.subject.write_text(self.header + self.row, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "multiple review decisions for lean4/A.lean"):
            load_reviews(self.root)

    def test_refuses_damaged_subject_rows(self):
        cases = [("path\treason\n", "unexpected review columns"),
                 (self.header + "lean4/B.lean\n", "incomplete or extra"),
                 (self.header + self.row.rstrip("\n") + "\textra\n", "incomplete or extra"),
                 (self.header + self.row.replace("Finite sum", "  "), "incomplete or extra"),
                 (self.header + self.row.replace("a" * 64, "z" * 64), "invalid SHA-256"),
                 (self.header + self.row.replace("relocate_math", "relcoate_math"), "unknown disposition")]
        for contents, message in cases:
            with self.subTest(message=message):
                self.subject.write_text(contents, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, message):
                    load_reviews(self.root)

    def test_checks_source_home_and_evidence_paths(self):
        cases = [
            (self.row.replace("lean4/A.lean", "lean4/../lean4/A.lean", 1), "invalid Lean source path"),
            (self.row.replace("fm/lean/math/A.lean", "fm/lean/math/../../A.lean"), "invalid canonical path"),
            (self.row.replace("fm/lean/math/A.lean", "fm/lean/A.lean"), "not a valid home"),
            (self.row.replace("relocate_math", "retain_verification_fixture"), "not a valid home"),
            (self.row.replace("lakefile.toml#A", "../lakefile.toml#A"), "invalid evidence reference"),
        ]
        for contents, message in cases:
            with self.subTest(message=message):
                (self.root / "reviews.tsv").write_text(self.header + contents, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, message):
                    load_reviews(self.root)
        (self.root / "reviews.tsv").write_text(self.header + self.row, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "source outside the review input"):
            load_reviews(self.root, {"lean4/B.lean"})

    def test_changed_shared_owner_stays_stale_even_with_a_fixture(self):
        decisions = load_reviews(self.root)
        path = "lean4/A.lean"
        row = decisions[path]
        row.update(disposition="retain_shared_implementation", canonical_path="fm/lean/A.lean")
        fixture = {"role": "challenge", "dag_node": "TEST"}
        self.assertEqual(review(path, row["sha256"], [row["canonical_path"]], decisions, {})["status"], "reviewed")
        self.assertEqual(review(path, row["sha256"], [], decisions, {}, fixture)["status"], "stale")
        self.assertEqual(review(path, "b" * 64, [row["canonical_path"]], decisions, {}, fixture)["status"], "stale")
        row["canonical_path"] = path
        self.assertEqual(review(path, row["sha256"], [], decisions, {})["status"], "reviewed")

    def test_rejects_broken_evidence_and_lake_targets(self):
        for ref, message in [("lakefile.toml#MissingOwnershipTarget", "Unknown Lake target"),
                             ("governance/no-such-ownership-evidence.json", "Missing review evidence")]:
            with self.subTest(ref=ref), self.assertRaisesRegex(ValueError, message):
                check_review_evidence("HEAD", {"lean4/A.lean": {"evidence": ref}})

    def test_checkpoint_validates_source_sha_independently_of_catalogue_hash(self):
        path, data = "lean4/A.lean", b"def a := 0\n"
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        row = {"path": path, "revision": REVIEW_INPUT, "git_blob": blob, "sha256": "a" * 64}
        contents = (json.dumps(row) + "\n").encode()
        (self.root / "catalog.jsonl").write_bytes(contents)
        (self.root / "summary.json").write_text(json.dumps({
            "revision": REVIEW_INPUT, "paths": 1, "catalog_sha256": hashlib.sha256(contents).hexdigest(),
        }), encoding="utf-8")
        with patch("compare_moves.tree", return_value=[(path, "100644", "blob", blob)]), \
                patch("compare_moves.pinned_blobs", return_value=[(path, data)]), \
                self.assertRaisesRegex(ValueError, "SHA-256 differs from pinned source"):
            read_checkpoint(self.root)
