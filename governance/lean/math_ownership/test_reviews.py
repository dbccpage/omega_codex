import tempfile
import unittest
from pathlib import Path

from audit import REVIEW_COLUMNS, load_reviews, review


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
