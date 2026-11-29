"""Regression controls for the six-form application policy."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_normal_forms_application as review


class ApplicationReviewTests(unittest.TestCase):
    def setUp(self):
        self.policy = json.loads(review.DEFAULT.read_bytes())
        forms = {entry["id"]: entry for entry in self.policy["forms"]}
        self.six = forms["nf.classical.6nf"]
        self.asrf = forms["nf.recursion.asrf"]

    def test_reviewed_policy(self):
        review.check(self.policy)

    def test_wrong_existing_evidence(self):
        substitutions = (
            ("source", {**self.six["source"], "symbol": "check_5nf"}, "wrong source binding"),
            ("historical_record", self.asrf["historical_record"], "wrong historical record"),
            ("reference_test", self.asrf["reference_test"], "wrong reference test binding"),
        )
        for field, value, reason in substitutions:
            with self.subTest(field=field), patch.dict(self.six, {field: value}):
                with self.assertRaisesRegex(ValueError, f"nf.classical.6nf: {reason}"):
                    review.check(self.policy)

    def test_historical_envelope_subject(self):
        name = self.six["historical_record"]
        local_file = review.local_file
        original = json.loads(local_file(name).read_bytes())
        other = json.loads(local_file(self.asrf["historical_record"]).read_bytes())
        with tempfile.TemporaryDirectory() as directory:
            replacement = Path(directory) / "envelope.json"
            for field in ("artifact", "contract"):
                envelope = {**original, field: other[field]}
                replacement.write_text(json.dumps(envelope), encoding="utf-8")
                with self.subTest(field=field), patch.object(
                    review, "local_file", side_effect=lambda path: replacement if path == name else local_file(path)
                ):
                    with self.assertRaisesRegex(ValueError, "wrong historical subject"):
                        review.check(self.policy)

    def test_hash_symbol_status_and_scope_controls(self):
        for obj, field, value, reason in (
            (self.six["source"], "sha256", "0" * 64, "stale source"),
            (self.six["source"], "symbol", "absent_checker", "missing symbol"),
            (self.six, "status", "eligible", "eligibility change"),
            (self.six, "proof_obligations", "closed", "proof obligation closed"),
            (self.policy, "forms", self.policy["forms"][1:], "six-form coverage"),
            (self.six["source"], "path", "../outside.rs", "path escapes repository"),
        ):
            with self.subTest(field=field), patch.dict(obj, {field: value}):
                with self.assertRaisesRegex(ValueError, reason):
                    review.check(self.policy)


if __name__ == "__main__":
    unittest.main()
