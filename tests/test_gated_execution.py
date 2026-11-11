"""Execution evidence for environment-gated checks (review of PR #52, finding 1).

An env-gated unittest module exits 0 with every test skipped. These tests build a deliberately
skipped mutation suite and require that neither the receipt reader, the audit nor the gap
catalog reports it as executed. They need no Lean: the suites here are plain unittest modules.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import gated_execution as ge  # noqa: E402
from generate_test_gap_catalog import execution_evidence, split_existing_execution_items  # noqa: E402

GATED_SUITE = '''import os
import unittest


@unittest.skipUnless(os.environ.get(@GATE@) == "1", "gated")
class FakeMutations(unittest.TestCase):
    def test_one(self):
        self.assertTrue(True)

    def test_two(self):
        self.assertTrue(True)


if __name__ == "__main__":
    unittest.main()
'''.replace("@GATE@", '"OMEGA_TEST_LEAN_MUTATIONS"')  # kept out of this file's own text,
# so the gate scan does not take this test module for a gated suite

# gated, but skips even when the gate is set: the receipt must not count it as executed
ALWAYS_SKIPPED_SUITE = GATED_SUITE.replace(
    "    def test_two(self):\n        self.assertTrue(True)\n",
    "    def test_two(self):\n        self.skipTest(\"no lean on PATH\")\n")

FAILING_SUITE = GATED_SUITE.replace(
    "    def test_two(self):\n        self.assertTrue(True)\n",
    "    def test_two(self):\n        self.assertTrue(False)\n")

CHECK = "tests/test_fake_mutations.py"


class GatedExecutionTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        (self.root / "tests").mkdir()
        (self.root / "tests/__init__.py").write_text("", encoding="utf-8")
        (self.root / "lean4").mkdir()
        (self.root / "docs").mkdir()
        (self.root / "lean4/Fake.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
        (self.root / "docs/fake_verification.json").write_text("{}\n", encoding="utf-8")
        self.node = {"id": "DER-X", "artifacts": {
            "lean_file": "lean4/Fake.lean", "receipt_json": "docs/fake_verification.json",
            "python_checks": ["scripts/check_primitive_difference.py", CHECK]}}
        self.nodes = [self.node]
        self._write(GATED_SUITE)

    def tearDown(self):
        shutil.rmtree(self.root, ignore_errors=True)

    def _write(self, text):
        (self.root / CHECK).write_text(text, encoding="utf-8")

    def _record(self):
        rec = ge.build_receipt(CHECK, self.nodes, self.root)
        path = ge.receipt_path(CHECK, self.root)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(rec), encoding="utf-8")
        return rec

    def test_gate_is_detected(self):
        self.assertEqual(ge.gate_env(CHECK, self.root), ["OMEGA_TEST_LEAN_MUTATIONS"])
        self.assertEqual(ge.gate_env("tests/absent.py", self.root), [])

    def test_ungated_run_exits_zero_with_every_test_skipped(self):
        env = {k: v for k, v in os.environ.items() if k != "OMEGA_TEST_LEAN_MUTATIONS"}
        proc = subprocess.run([sys.executable, str(self.root / CHECK)], cwd=self.root, env=env,
                              capture_output=True, text=True, check=False)
        self.assertEqual(proc.returncode, 0)
        counts = ge.parse_unittest_output(proc.stdout + proc.stderr)
        self.assertEqual(counts, {"tests_run": 2, "failures": 0, "errors": 0, "skipped": 2})

    def test_no_receipt_is_not_executed(self):
        self.assertEqual(ge.classify(CHECK, self.nodes, self.root)["status"], ge.NO_RECEIPT)
        summary, recs = ge.node_gated_execution(self.node, self.nodes, self.root)
        self.assertEqual(summary, "UNVERIFIED")
        self.assertEqual([r["check"] for r in recs], [CHECK])

    def test_clean_gated_run_is_verified_and_bound(self):
        rec = self._record()
        self.assertEqual((rec["tests_run"], rec["skipped"], rec["result"]), (2, 0, "PASS"))
        self.assertEqual(rec["environment"], {"OMEGA_TEST_LEAN_MUTATIONS": "1"})
        self.assertEqual(set(rec["bound_sha256"]),
                         {CHECK, "lean4/Fake.lean", "docs/fake_verification.json"})
        self.assertEqual(ge.classify(CHECK, self.nodes, self.root)["status"], ge.VERIFIED)
        self.assertEqual(ge.node_gated_execution(self.node, self.nodes, self.root)[0], "VERIFIED")

    def test_receipt_goes_stale_when_bound_bytes_change(self):
        self._record()
        (self.root / "lean4/Fake.lean").write_text("theorem t : True := by trivial\n", encoding="utf-8")
        self.assertEqual(ge.classify(CHECK, self.nodes, self.root)["status"], ge.STALE)

    def test_receipt_goes_stale_when_suite_changes(self):
        self._record()
        self._write(GATED_SUITE + "\n")
        self.assertEqual(ge.classify(CHECK, self.nodes, self.root)["status"], ge.STALE)

    def test_suite_that_skips_under_the_gate_is_refused(self):
        self._write(ALWAYS_SKIPPED_SUITE)
        rec = self._record()
        self.assertEqual((rec["skipped"], rec["result"]), (1, "FAIL"))
        self.assertEqual(ge.classify(CHECK, self.nodes, self.root)["status"], ge.SKIPPED)

    def test_hand_written_receipt_with_skips_is_refused(self):
        rec = self._record()
        rec.update({"skipped": 2, "tests_run": 2})
        ge.receipt_path(CHECK, self.root).write_text(json.dumps(rec), encoding="utf-8")
        self.assertEqual(ge.classify(CHECK, self.nodes, self.root)["status"], ge.SKIPPED)

    def test_receipt_without_the_gate_set_is_refused(self):
        rec = self._record()
        rec["environment"] = {}
        ge.receipt_path(CHECK, self.root).write_text(json.dumps(rec), encoding="utf-8")
        self.assertEqual(ge.classify(CHECK, self.nodes, self.root)["status"], ge.SKIPPED)

    def test_failing_suite_is_refused(self):
        self._write(FAILING_SUITE)
        rec = self._record()
        self.assertEqual((rec["failures"], rec["result"]), (1, "FAIL"))
        self.assertEqual(ge.classify(CHECK, self.nodes, self.root)["status"], ge.FAILED)

    def test_malformed_receipt_is_refused(self):
        path = ge.receipt_path(CHECK, self.root)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("{not json", encoding="utf-8")
        self.assertEqual(ge.classify(CHECK, self.nodes, self.root)["status"], ge.MALFORMED)

    def test_ungated_checks_are_not_listed(self):
        rec = ge.classify("scripts/check_primitive_difference.py", self.nodes, self.root)
        self.assertEqual(rec["status"], ge.UNGATED)

    def test_parse_failed_summary(self):
        text = "Ran 7 tests in 0.1s\n\nFAILED (failures=2, errors=1, skipped=3)\n"
        self.assertEqual(ge.parse_unittest_output(text),
                         {"tests_run": 7, "failures": 2, "errors": 1, "skipped": 3})


class GapCatalogSplitTests(unittest.TestCase):
    def test_execution_request_for_an_existing_check_is_not_missing(self):
        items = [f"Full mutation suite execution via {CHECK}.",
                 f"Extend the 20 statement mutants in {CHECK} with new mutants.",
                 "Characters with values in a larger group."]
        missing, existing = split_existing_execution_items(items, [CHECK])
        self.assertEqual(missing, items[1:])
        self.assertEqual(existing, [{"item": items[0], "checks": [CHECK]}])

    def test_evidence_follows_the_audit_gate_state(self):
        audit_node = {"facets": {"mechanization": {"gated_checks": [
            {"check": CHECK, "status": ge.SKIPPED}]}}}
        rows = execution_evidence([], audit_node, [CHECK])
        self.assertEqual([(r["check"], r["execution_status"], r["sufficient"]) for r in rows],
                         [(CHECK, ge.SKIPPED, False)])
        audit_node["facets"]["mechanization"]["gated_checks"][0]["status"] = ge.VERIFIED
        self.assertTrue(execution_evidence([], audit_node, [CHECK])[0]["sufficient"])


class RepositoryAuditTests(unittest.TestCase):
    """The committed audit and catalog keep the distinction."""

    @classmethod
    def setUpClass(cls):
        cls.audit = json.loads((ROOT / "dag/tripartite_correspondence_audit.json").read_text(encoding="utf-8"))
        cls.dag = json.loads((ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))
        cls.catalog = json.loads((ROOT / "dag/test_gap_catalog.json").read_text(encoding="utf-8"))

    def test_audit_never_reports_an_exit_code_it_did_not_observe(self):
        for n in self.audit["nodes"]:
            mech = n["facets"]["mechanization"]
            self.assertNotEqual(mech["execution_status"], "EXIT_ZERO", n["id"])
            if mech["status"] == "VERIFIED":
                self.assertEqual(mech["presence_status"], "ALL_PRESENT", n["id"])

    def test_perfected_nodes_have_verified_gated_execution(self):
        for n in self.audit["nodes"]:
            if n["classification"] in ("PERFECTED", "CONDITIONALLY_PERFECTED"):
                self.assertNotEqual(n["facets"]["mechanization"]["gated_execution_status"],
                                    "UNVERIFIED", n["id"])

    def test_audit_gate_state_matches_the_receipts_on_disk(self):
        nodes = self.dag["nodes"]
        by_id = {n["id"]: n for n in nodes}
        for n in self.audit["nodes"]:
            summary, recs = ge.node_gated_execution(by_id[n["id"]], nodes, ROOT)
            mech = n["facets"]["mechanization"]
            self.assertEqual(mech["gated_execution_status"], summary, n["id"])
            self.assertEqual([(r["check"], r["status"]) for r in mech["gated_checks"]],
                             [(r["check"], r["status"]) for r in recs], n["id"])

    def test_der330_mutation_run_is_bound_to_a_receipt(self):
        node = next(n for n in self.audit["nodes"] if n["id"] == "DER-330")
        mech = node["facets"]["mechanization"]
        self.assertEqual(mech["gated_execution_status"], "VERIFIED")
        rec = json.loads((ROOT / ge.RECEIPT_DIR / "test_exchange_sign_character_mutations.json")
                         .read_text(encoding="utf-8"))
        self.assertEqual(rec["environment"], {"OMEGA_TEST_LEAN_MUTATIONS": "1"})
        self.assertGreater(rec["tests_run"], 0)
        self.assertEqual((rec["skipped"], rec["failures"], rec["errors"]), (0, 0, 0))
        self.assertRegex(rec["commit"], r"^[0-9a-f]{40}$")
        self.assertIn("4.33.0", rec["lean_version"])

    def test_der330_operational_bridge_is_an_open_obligation(self):
        owe = next(n for n in self.dag["nodes"] if n["id"] == "OWE-110")
        self.assertEqual((owe["bucket"], owe["status_detail"]), ("OWED", "OPEN_PROOF_OBLIGATION"))
        edges = [(e["from"], e["to"], e["kind"]) for e in self.dag["edges"]]
        self.assertIn(("DER-330", "OWE-110", "motivates_bridge"), edges)
        # a classification over supplied characters, not conditional on the bridge
        self.assertNotIn(("OWE-110", "DER-330", "requires_admission"), edges)
        node = next(n for n in self.audit["nodes"] if n["id"] == "DER-330")
        self.assertEqual(node["classification"], "PERFECTED")

    def test_catalog_counts_existing_and_missing_apart(self):
        census = self.catalog["census_summary"]
        rows = [r for n in self.catalog["nodes"].values() for r in n["existing_tests_execution_evidence"]]
        self.assertEqual(census["existing_tests_with_sufficient_execution_evidence"],
                         sum(1 for r in rows if r["sufficient"]))
        self.assertEqual(census["existing_tests_with_insufficient_execution_evidence"],
                         sum(1 for r in rows if not r["sufficient"]))
        for nid, n in self.catalog["nodes"].items():
            checks = n["current_coverage"]["python_checks"]
            for key in ("missing_unit_tests", "missing_integration_tests",
                        "missing_end_to_end_tests", "missing_mutation_tests"):
                missing, existing = split_existing_execution_items(n[key], checks)
                self.assertEqual(existing, [], f"{nid} {key}: an existing check listed as missing")


if __name__ == "__main__":
    unittest.main()
