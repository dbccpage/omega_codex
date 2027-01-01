import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from jsonschema import ValidationError

from validate_template import Draft202012Validator, HERE, SCHEMA, VALIDATOR, decision_prompt, validate_batch, verify_artifacts


class TemplateTests(unittest.TestCase):
    def setUp(self):
        self.blank = json.loads((HERE / "results.template.json").read_text())
        self.examples = [json.loads(line) for line in (HERE / "cases.example.jsonl").read_text().splitlines()]

    def test_distributed_files(self):
        Draft202012Validator.check_schema(SCHEMA)
        validate_batch(self.blank, [])
        for record in self.examples:
            VALIDATOR.validate(record)

    def test_prompt_excludes_post_decision_evidence(self):
        prompt = decision_prompt(self.examples[0])
        self.assertEqual(set(prompt), {"input", "observations"})
        self.assertEqual([c["name"] for c in prompt["observations"]], ["archived Lean replay"])

    def test_digest_is_checked_against_artifact_bytes(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            cases = root / "cases.jsonl"
            cases.write_bytes(b"")
            entry = next(a for a in self.blank["artifacts"] if a["path"] == "cases.jsonl")
            entry.update(status="present", sha256="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
            verify_artifacts(self.blank, root, cases)
            cases.write_text("changed")
            with self.assertRaisesRegex(ValueError, "digest differs"):
                verify_artifacts(self.blank, root, cases)

    def test_empty_run_cannot_be_approved(self):
        self.blank["publication"]["state"] = "approved"
        with self.assertRaises(ValidationError):
            validate_batch(self.blank, [])

    def test_quarantine_cannot_enter_train(self):
        self.examples[0]["split"] = "train"
        with self.assertRaises(ValidationError):
            VALIDATOR.validate(self.examples[0])

    def test_case_identity_and_axiom_budget(self):
        record = self.examples[0]
        self.blank.update(status="partial", batch_id=record["batch_id"])
        validate_batch(self.blank, self.examples)
        with self.assertRaisesRegex(ValueError, "duplicate case ID"):
            validate_batch(self.blank, [record, record])
        record["target"]["axiom_comparison"]["proposed_owner"].append("added")
        with self.assertRaisesRegex(ValueError, "inconsistent axiom"):
            validate_batch(self.blank, [record])
