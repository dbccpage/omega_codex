"""Mechanical safeguards for explicit human/model source-review decisions."""
import copy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

from jsonschema.exceptions import ValidationError
from governance.rust.math_ownership import census as c
from governance.rust.math_ownership import inspection as i


class InspectionTests(unittest.TestCase):
    def setUp(self):
        self.inputs = {"code/rust/a.rs": b"pub fn alpha() {}\n",
                       "code/rust/b.rs": b"pub fn beta() {}\n"}
        self.schema = json.loads((i.HERE / "file_record.schema.json").read_bytes())
        self.base = c.make_records(self.inputs, [], {}, {})
        self.decision = {k: copy.deepcopy(self.base[0][k]) for k in i.REVIEW_KEYS}
        self.decision.update(classification="non_math", dirty=False)
        self.decision["review"] = {"status": "complete", "reviewed_sha256": self.base[0]["sha256"],
                                  "actual_behavior": "Defines a fixture function with an empty body.",
                                  "evidence": [{"symbol": "alpha", "start_line": 1, "end_line": 1}]}

    def finding(self):
        return {"finding_id": "fixture-1", "capability": "fixture",
                "evidence": {"symbol": "alpha", "start_line": 1, "end_line": 1},
                "reason": "A scoped test finding.", "status": "open",
                "canonical_provider": None, "remediation": None}

    def view(self, decisions=None, providers=None, inputs=None):
        return i.build_view(self.base, decisions if decisions is not None else [self.decision],
                            inputs if inputs is not None else self.inputs, providers or [], self.schema)

    def test_unreviewed_files_never_become_clean_or_classified(self):
        result = self.view()
        self.assertEqual(result[0]["classification"], "non_math")
        self.assertFalse(result[0]["dirty"])
        self.assertIsNone(result[1]["classification"])
        self.assertIsNone(result[1]["dirty"])
        self.assertEqual(result[1]["review"]["status"], "not_reviewed")
        self.assertIsNone(self.base[0]["classification"])

    def test_missing_census_rows_and_stale_unreviewed_rows_are_rejected(self):
        self.base.pop()
        with self.assertRaisesRegex(c.CensusError, "cover the Rust source set"):
            self.view()
        self.base = c.make_records(self.inputs, [], {}, {})
        self.base[1]["bytes"] += 1
        with self.assertRaisesRegex(c.CensusError, "Stale census"):
            self.view()

    def test_dirty_matches_open_findings(self):
        self.decision["findings"] = [self.finding()]
        with self.assertRaisesRegex(c.CensusError, "Dirty"):
            self.view()
        self.decision["dirty"] = True
        self.assertTrue(self.view()[0]["dirty"])
        self.decision["findings"] = []
        with self.assertRaisesRegex(c.CensusError, "Dirty"):
            self.view()

    def test_source_hash_and_review_hash_are_both_bound(self):
        changed = dict(self.inputs, **{"code/rust/a.rs": b"pub fn changed() {}\n"})
        with self.assertRaisesRegex(c.CensusError, "Stale (census|review)"):
            self.view(inputs=changed)
        self.decision["review"]["reviewed_sha256"] = "0" * 64
        with self.assertRaisesRegex(c.CensusError, "current-hash"):
            self.view()

    def test_spans_must_have_real_lines_and_symbols(self):
        for span in ({"symbol": "alpha", "start_line": 2, "end_line": 1},
                     {"symbol": "alpha", "start_line": 1, "end_line": 2},
                     {"symbol": "missing", "start_line": 1, "end_line": 1}):
            with self.subTest(span=span):
                self.decision["review"]["evidence"] = [span]
                with self.assertRaises(c.CensusError):
                    self.view()

    def test_evidence_rows_match_rust_parser_with_non_lf_separators(self):
        examples = (b"/* controls \v \f \r\r */\nfn alpha() {}\n",
                    "/* separator \u2028 */\nfn alpha() {}\n".encode())
        parser = c.References(Path.cwd(), {}).parser
        for data in examples:
            with self.subTest(data=data):
                function = next(node for node in parser.parse(data).root_node.named_children
                                if node.type == "function_item")
                self.assertEqual(function.start_point.row + 1, 2)
                self.assertGreater(len(data.decode().splitlines()), len(i.source_lines(data)))
                i.check_span({"symbol": "alpha", "start_line": 2, "end_line": 2}, data)
                with self.assertRaises(c.CensusError):
                    i.check_span({"symbol": "alpha", "start_line": 3, "end_line": 3}, data)

    def test_empty_source_requires_the_explicit_file_evidence_span(self):
        i.check_span({"symbol": None, "start_line": 1, "end_line": 1}, b"")
        for span in ({"symbol": "alpha", "start_line": 1, "end_line": 1},
                     {"symbol": "", "start_line": 1, "end_line": 1},
                     {"symbol": None, "start_line": 1, "end_line": 2},
                     {"symbol": None, "start_line": 0, "end_line": 0}):
            with self.subTest(span=span):
                with self.assertRaises(c.CensusError):
                    i.check_span(span, b"")

    def test_empty_file_review_survives_collection_and_completion_check(self):
        inputs = {"code/rust/empty.rs": b"", "code/rust/blank.rs": b"\n"}
        with tempfile.TemporaryDirectory() as name:
            root = Path(name).resolve()
            out = root / "governance/rust/math_ownership"
            out.mkdir(parents=True)
            for file in ("census.py", "requirements.txt", "file_record.schema.json", "exclusions.json", "inspection.py"):
                shutil.copyfile(i.HERE / file, out / file)
            (out / "inspection_tests").mkdir()
            shutil.copyfile(Path(__file__), out / "inspection_tests/test_inspection.py")
            for path, data in inputs.items():
                source = root / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_bytes(data)
            c.run(root, "git", "init", "-q")
            with patch.object(c, "HERE", out), patch.object(c, "cargo_targets", return_value=[]):
                artifacts = c.collect(root, out, "fixture", "fixture")
            c.publish(out, artifacts, None)
            decisions = []
            for row in i.rows(out / "files.jsonl"):
                decision = {key: copy.deepcopy(row[key]) for key in i.REVIEW_KEYS}
                decision.update(classification="non_math", dirty=False)
                decision["review"] = {
                    "status": "complete", "reviewed_sha256": row["sha256"],
                    "actual_behavior": "Declares no Rust items or executable mathematics.",
                    "evidence": [{"symbol": None, "start_line": 1, "end_line": 1}],
                }
                decisions.append(decision)
            (out / "reviews.jsonl").write_bytes(b"".join(c.encode(row) for row in decisions))
            (out / "providers.jsonl").write_bytes(b"")
            with patch.object(i, "HERE", out):
                with patch.object(sys, "argv", ["inspection", "--require-complete"]):
                    i.main()
                with patch.object(sys, "argv", ["inspection", "--check", "--require-complete"]):
                    i.main()
            progress = json.loads((out / "review_progress.json").read_bytes())
            self.assertEqual((progress["status"], progress["reviewed"], progress["pending"]),
                             ("complete", 2, 0))
            empty = next(row for row in i.rows(out / "ownership.jsonl") if row["path"].endswith("/empty.rs"))
            self.assertEqual(empty["bytes"], 0)
            self.assertEqual(empty["review"]["evidence"],
                             [{"symbol": None, "start_line": 1, "end_line": 1}])

    def test_only_the_two_classifications_are_accepted(self):
        self.decision["classification"] = "mixed"
        with self.assertRaises(ValidationError):
            self.view()

    def test_orphan_duplicate_and_altered_identity_are_rejected(self):
        with self.assertRaisesRegex(c.CensusError, "Duplicate"):
            self.view([self.decision, self.decision])
        self.decision["file_id"] = "wrong"
        with self.assertRaisesRegex(c.CensusError, "identity"):
            self.view()

    def test_provider_candidates_need_current_catalog_evidence(self):
        self.decision["dirty"] = True
        self.decision["findings"] = [self.finding()]
        provider = {"package": "fixture", "path": "code/rust/b.rs", "symbol": "beta",
                    "sha256": c.digest(self.inputs["code/rust/b.rs"]),
                    "evidence": [{"symbol": "beta", "start_line": 1, "end_line": 1}],
                    "contract": "Empty fixture function.", "limits": "No mathematical contract."}
        self.decision["findings"][0]["canonical_provider"] = {
            "package": "fixture", "path": provider["path"], "symbol": "beta",
            "status": "candidate", "contract_comparison": "Unverified fixture candidate."}
        with self.assertRaisesRegex(c.CensusError, "catalog"):
            self.view()
        self.assertTrue(self.view(providers=[provider])[0]["dirty"])
        provider["sha256"] = "0" * 64
        with self.assertRaisesRegex(c.CensusError, "Stale provider"):
            self.view(providers=[provider])

    def test_actual_collection_binds_all_inputs_and_refuses_changed_sources(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name).resolve()
            out = root / "governance/rust/math_ownership"
            out.mkdir(parents=True)
            for file in ("census.py", "requirements.txt", "file_record.schema.json", "exclusions.json", "inspection.py"):
                shutil.copyfile(i.HERE / file, out / file)
            (out / "inspection_tests").mkdir()
            shutil.copyfile(Path(__file__), out / "inspection_tests/test_inspection.py")
            for path, data in self.inputs.items():
                p = root / path
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(data)
            c.run(root, "git", "init", "-q")
            with patch.object(c, "HERE", out), patch.object(c, "cargo_targets", return_value=[]):
                artifacts = c.collect(root, out, "fixture", "fixture")
            c.publish(out, artifacts, None)
            (out / "reviews.jsonl").write_bytes(c.encode(self.decision))
            (out / "providers.jsonl").write_bytes(b"")
            result = i.collect(root)
            progress = json.loads(result["review_progress.json"])
            self.assertEqual(progress["reviewed"], 1)
            self.assertEqual(progress["pending"], 1)
            self.assertEqual(progress["status"], "in_progress")
            (root / "code/rust/b.rs").write_bytes(b"changed unreviewed source")
            with self.assertRaisesRegex(c.CensusError, "Sources differ"):
                i.collect(root)

    def resolved_reuse(self):
        provider = {"package": "fixture", "path": "code/rust/b.rs", "symbol": "beta",
                    "sha256": c.digest(self.inputs["code/rust/b.rs"]),
                    "evidence": [{"symbol": "beta", "start_line": 1, "end_line": 1}],
                    "contract": "Empty fixture function.", "limits": "No mathematical contract."}
        finding = self.finding()
        finding.update(status="resolved", canonical_provider={
            "package": provider["package"], "path": provider["path"], "symbol": provider["symbol"],
            "status": "existing_verified", "contract_comparison": "Fixture contract comparison."},
            remediation={"action": "reuse_provider", "status": "verified",
                         "destination": provider["path"], "callers": ["alpha"],
                         "preserved_contracts": ["Empty body."], "tests": ["fixture test command"]})
        self.decision["findings"] = [finding]
        return provider, finding

    def test_resolved_reuse_retains_finding_and_current_provider_evidence(self):
        provider, finding = self.resolved_reuse()
        row = self.view(providers=[provider])[0]
        self.assertFalse(row["dirty"])
        self.assertEqual(row["findings"][0], finding)
        provider["sha256"] = "0" * 64
        with self.assertRaisesRegex(c.CensusError, "Stale provider"):
            self.view(providers=[provider])

    def test_resolved_reuse_requires_complete_verified_routine_and_provider(self):
        provider, original = self.resolved_reuse()
        for field, value in (("status", "proposed"), ("destination", None),
                             ("destination", "code/rust/a.rs"), ("callers", []),
                             ("preserved_contracts", []), ("tests", []), ("tests", [" "])):
            with self.subTest(field=field, value=value):
                changed = copy.deepcopy(original)
                changed["remediation"][field] = value
                self.decision["findings"] = [changed]
                with self.assertRaises(c.CensusError):
                    self.view(providers=[provider])
        for replacement in (None, dict(original["canonical_provider"], status="candidate")):
            with self.subTest(provider=replacement):
                changed = copy.deepcopy(original)
                changed["canonical_provider"] = replacement
                self.decision["findings"] = [changed]
                with self.assertRaises(c.CensusError):
                    self.view(providers=[provider])
        self.decision["findings"] = [dict(original, remediation=None)]
        with self.assertRaises(c.CensusError):
            self.view(providers=[provider])

    def test_proposed_routine_keeps_finding_open_and_dirty(self):
        provider, finding = self.resolved_reuse()
        finding["status"] = "open"
        finding["canonical_provider"]["status"] = "candidate"
        finding["remediation"]["status"] = "proposed"
        self.decision["dirty"] = True
        self.assertTrue(self.view(providers=[provider])[0]["dirty"])
        finding["remediation"]["status"] = "verified"
        with self.assertRaises(c.CensusError):
            self.view(providers=[provider])
        finding["remediation"]["status"] = "proposed"
        finding["canonical_provider"]["status"] = "existing_verified"
        with self.assertRaises(c.CensusError):
            self.view(providers=[provider])


if __name__ == "__main__":
    unittest.main()
