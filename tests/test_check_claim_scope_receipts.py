"""Tests for scripts/check_claim_scope_receipts.py. OPERATIONAL check.

INJECTIONS follows the convention of scripts/check_mutation_census.py: each entry
names one declared refusal code and a callable returning the codes the check emits
on one corrupted input; the census requires exactly that code.
"""
from __future__ import annotations

import copy
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_claim_scope_receipts.py"
spec = importlib.util.spec_from_file_location("check_claim_scope_receipts", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RECEIPT = {
    "verified": True,
    "source": "lean4/Toy.lean",
    "theorems_checked": 2,
    "allowed_axioms": ["Quot.sound", "propext"],
    "dependencies": {"a": ["propext"], "b": []},
}
NODE = {
    "id": "DER-1",
    "bucket": "DERIVED",
    "title": "Toy",
    "statement": "Toy (2 theorems, zero sorry, zero Classical.choice): a toy.",
    "python_module": None,
    "artifacts": {"lean_module": "Toy", "receipt_json": "docs/toy_verification.json",
                  "lean_theorems": ["a", "b"], "python_checks": []},
}
DAG = {
    "claim_hygiene_scope": {"supports": "1 derived result checked by 2 theorems across 1 Lean modules."},
    "lean_inventory": [{"module": "Toy", "theorems_checked": 2}],
    "nodes": [NODE],
}
AUDITOR_SRC = 'ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}\n'


def run_fixture(dag=None, receipt=None, auditor=False, strict=False, write_receipt=True):
    dag = copy.deepcopy(DAG if dag is None else dag)
    receipt = copy.deepcopy(RECEIPT if receipt is None else receipt)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "docs").mkdir()
        if write_receipt:
            (root / "docs/toy_verification.json").write_text(json.dumps(receipt), encoding="utf-8")
        auditor_path = root / "pkg/axiom_auditor.py"
        if auditor:
            auditor_path.parent.mkdir()
            auditor_path.write_text(AUDITOR_SRC, encoding="utf-8")
        return m.check_dag(dag, root=root, auditor_path=auditor_path, strict_auditor=strict)


def codes_of(**kw):
    return m.codes(run_fixture(**kw))


def _with_node(**changes):
    dag = copy.deepcopy(DAG)
    for key, value in changes.items():
        if key == "artifacts":
            dag["nodes"][0]["artifacts"].update(value)
        else:
            dag["nodes"][0][key] = value
    return dag


def _auditor_dag():
    return _with_node(python_module="pkg/toy.py")


INJECTIONS = [
    {"code": "CLAIM_SCOPE_EXCEEDS_EVIDENCE", "name": "receipt_allows_choice",
     "run": lambda: codes_of(receipt=dict(RECEIPT, allowed_axioms=["Classical.choice", "propext"]))},
    {"code": "CLAIM_SCOPE_EXCEEDS_EVIDENCE", "name": "theorem_count_overclaim",
     "run": lambda: codes_of(dag=_with_node(statement="Toy (3 theorems): a toy."))},
    {"code": "RECEIPT_MISSING", "name": "receipt_file_absent",
     "run": lambda: codes_of(write_receipt=False)},
    {"code": "RECEIPT_UNVERIFIED", "name": "receipt_verified_false",
     "run": lambda: codes_of(receipt=dict(RECEIPT, verified=False))},
    {"code": "INVENTORY_INCOMPLETE", "name": "receipt_with_no_dependency_rows",
     "run": lambda: codes_of(receipt=dict(RECEIPT, dependencies={}))},
    {"code": "INVENTORY_INCOMPLETE", "name": "node_theorems_absent_from_receipt",
     "run": lambda: codes_of(dag=_with_node(statement="Toy (zero Classical.choice): x",
                                            artifacts={"lean_theorems": ["zzz", "yyy"]}))},
    {"code": "AUDITOR_WIDER_THAN_CLAIM", "name": "auditor_allows_choice_strict",
     "run": lambda: codes_of(dag=_auditor_dag(), auditor=True, strict=True)},
    {"code": "GLOBAL_SCOPE_COUNT_MISMATCH", "name": "stale_global_count",
     "run": lambda: codes_of(dag=dict(copy.deepcopy(DAG), claim_hygiene_scope={"supports": "75 derived results."}))},
    {"code": "NO_CLAIMS_EXTRACTED", "name": "claims_removed",
     "run": lambda: codes_of(dag=_with_node(statement="Toy: a toy."))},
    {"code": "PRODUCER_VERDICT_FIELD", "name": "verified_flag_added",
     "run": lambda: codes_of(dag=dict(copy.deepcopy(DAG), verified=True))},
    {"code": "MALFORMED_DAG", "name": "empty_object",
     "run": lambda: m.codes(m.check_dag({}))},
]


class ScopeSubsetFixtures(unittest.TestCase):
    """The four PFP@8050c66 scope_falsifier_fixtures.json cases."""

    def test_pfp_fixture_cases(self):
        cases = [(["finite", "general"], ["finite"], True), (["finite"], ["finite", "general"], False),
                 (["formal"], ["computed"], True), (["computed"], ["computed"], False)]
        for claim, evidence, hit in cases:
            self.assertEqual(bool(m.scope_exceeds(claim, evidence)), hit, (claim, evidence))


class ClaimScope(unittest.TestCase):
    def test_positive_fixture_passes(self):
        report = run_fixture()
        self.assertEqual(report["refusals"], [])
        self.assertEqual(report["claims"], 3)

    def test_labels(self):
        self.assertEqual(m.claim_labels(NODE),
                         {"excludes:Classical.choice", "excludes:sorryAx", "theorem_count:2"})
        self.assertIn("excludes:Classical.choice",
                      m.claim_labels({"title": "Choice-Free Toy", "statement": ""}))
        self.assertEqual(m.claim_labels({"title": "", "statement": "Toy (Slice S2, 6 theorems, x)"}),
                         {"theorem_count:6"})

    def test_slice_count_matches_node_theorems(self):
        dag = _with_node(statement="Toy (Slice S1, 1 theorems): a toy.",
                         artifacts={"lean_theorems": ["a"]})
        self.assertEqual(m.codes(run_fixture(dag=dag)), [])

    def test_auditor_reported_but_not_refused_by_default(self):
        report = run_fixture(dag=_auditor_dag(), auditor=True)
        self.assertEqual(report["refusals"], [])
        self.assertEqual([a["code"] for a in report["advisories"]], ["AUDITOR_WIDER_THAN_CLAIM"])

    def test_auditor_reads_source_without_import(self):
        self.assertIn("Classical.choice", m.auditor_allowed())

    def test_injections_exact(self):
        for inj in INJECTIONS:
            with self.subTest(inj["name"]):
                self.assertEqual(list(inj["run"]()), [inj["code"]])

    def test_inventory_rows_must_match_theorems_checked(self):
        self.assertEqual(codes_of(receipt=dict(RECEIPT, dependencies={"a": ["propext"]})),
                         ["INVENTORY_INCOMPLETE"])
        self.assertEqual(codes_of(receipt=dict(RECEIPT, theorems_checked=True)),
                         ["INVENTORY_INCOMPLETE"])
        self.assertEqual(codes_of(dag=_with_node(artifacts={"lean_theorems": []})),
                         ["INVENTORY_INCOMPLETE"])

    def test_malformed_rows_are_refused_not_raised(self):
        self.assertEqual(codes_of(receipt=dict(RECEIPT, dependencies={"a": [["Classical.choice"]], "b": []})),
                         ["RECEIPT_UNVERIFIED"])
        dag = dict(copy.deepcopy(DAG), lean_inventory=[{"module": "Toy", "theorems_checked": "x"}])
        self.assertEqual(codes_of(dag=dag), ["MALFORMED_DAG"])
        dag = dict(copy.deepcopy(DAG), lean_inventory=["Toy"])
        self.assertEqual(codes_of(dag=dag), ["MALFORMED_DAG"])

    def test_receipt_path_outside_root_is_missing(self):
        # A valid receipt outside the root must not be read as the node's evidence.
        with tempfile.TemporaryDirectory() as outside:
            path = Path(outside) / "toy_verification.json"
            path.write_text(json.dumps(RECEIPT), encoding="utf-8")
            self.assertEqual(codes_of(dag=_with_node(artifacts={"receipt_json": str(path)})),
                             ["RECEIPT_MISSING"])

    def test_lean_theorems_count_phrase_is_parsed(self):
        self.assertEqual(codes_of(dag=_with_node(statement="Toy (3 Lean theorems, zero sorry): x")),
                         ["CLAIM_SCOPE_EXCEEDS_EVIDENCE"])

    def test_other_count_and_choice_phrases_are_listed(self):
        for text in ("Toy, 3 theorems, zero sorry: x", "Toy: no Classical.choice anywhere.",
                     "Toy: free of Classical.choice.", "Toy: 0 Classical.choice."):
            with self.subTest(text):
                report = run_fixture(dag=_with_node(statement=text + " (zero sorry)"))
                self.assertTrue(report["unparsed_scope_phrases"], text)
        report = run_fixture()
        self.assertEqual(report["unparsed_scope_phrases"], [])

    def test_global_advisory_flag_moves_count_mismatch(self):
        dag = dict(copy.deepcopy(DAG), claim_hygiene_scope={"supports": "75 derived results."})
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs").mkdir()
            (root / "docs/toy_verification.json").write_text(json.dumps(RECEIPT), encoding="utf-8")
            report = m.check_dag(dag, root=root, auditor_path=root / "none.py", global_advisory=True)
        self.assertEqual(report["refusals"], [])
        self.assertEqual([a["code"] for a in report["advisories"]], ["GLOBAL_SCOPE_COUNT_MISMATCH"])

    def test_current_dag_has_no_receipt_overclaim(self):
        report = m.check_dag(m.probe_positive())
        self.assertNotIn("CLAIM_SCOPE_EXCEEDS_EVIDENCE", m.codes(report))
        self.assertNotIn("MALFORMED_DAG", m.codes(report))
        self.assertNotIn("INVENTORY_INCOMPLETE", m.codes(report))
        # GLOBAL_SCOPE_COUNT_MISMATCH is excluded on purpose: the claim_hygiene_scope text
        # on main is stale (lead-owned DAG fix); the CLI exits 1 there until it is regenerated.
        self.assertGreater(report["claims"], 0)


if __name__ == "__main__":
    unittest.main()
