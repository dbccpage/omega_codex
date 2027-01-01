from copy import deepcopy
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

    def test_completed_review_reconciles_before_publication(self):
        # Synthetic records exercise the contract without releasing archived examples.
        result = self.blank
        result.update(status="complete", batch_id="synthetic")
        result["publication"]["state"] = "approved"
        result["stages"] = dict.fromkeys(result["stages"], "complete")
        result["selection"].update(actual_seeds=100, closure_modules=100, source_revision="1" * 40,
                                   inventory_sha256="2" * 64, selection_sha256="3" * 64,
                                   selection_rule="fixture", split_seed_commitment_sha256="4" * 64,
                                   lean_toolchain="fixture", tools=[{"name": "fixture", "file_sha256": "5" * 64}],
                                   memory_limit_bytes=1024, stage_limits="1s", candidate_budget=5)
        for artifact in result["artifacts"]:
            artifact.update(status="present", sha256="6" * 64)
        groups = SCHEMA["$defs"]["results"]["properties"]["measurements"]["anyOf"][0]["properties"]
        metrics = {key: dict.fromkeys(group["required"], 0) for key, group in groups.items()}
        result["measurements"] = metrics
        metrics["build"]["built"] = 100
        metrics["discovery"]["production_requests_selected"] = 1
        metrics["production_replay"]["confirmed"] = 1
        metrics["decisions"]["reuse_owner"] = 1
        metrics["dataset"].update(eligible=1, train=1)
        fixture = deepcopy(self.examples[0])
        fixture.update(batch_id="synthetic", origin="live", split="train")
        fixture["dataset"].update(disposition="eligible", reasons=[])
        fixture["provenance"].update(replay_binding="bound", license_status="verified", license_spdx="MIT")
        cases = [fixture]
        for kind in SCHEMA["$defs"]["case"]["properties"]["control_kind"]["enum"]:
            control = deepcopy(self.examples[0])
            control.update(batch_id="synthetic", case_id=kind, cohort="control", control_kind=kind,
                           control_outcome="passed", origin="live")
            cases.append(control)
            metrics["controls"]["passed"] += 1
        validate_batch(result, cases)
        with self.assertRaisesRegex(ValueError, "missing required control"):
            validate_batch(result, cases[:-1])
        metrics["dataset"]["test"] = 1
        with self.assertRaisesRegex(ValueError, "split total differs"):
            validate_batch(result, cases)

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
