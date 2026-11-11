"""The evidence_class of a DAG node is witnessed by its artifacts, never by metadata alone.

Review of #43, ASK-04: the audit generator copied evidence_class from the DAG unchecked. Each
mutation below promotes or mislabels a real node; the validator and the audit generator must
both refuse it, and the unmutated DAG must pass.
"""
from __future__ import annotations

import copy
import importlib.util
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import dag_evidence_class as ec  # noqa: E402

spec = importlib.util.spec_from_file_location("dag_validator_ec", ROOT / "scripts/validate_derivation_dag.py")
validator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(validator)


def node(data, code):
    return next(n for n in data["nodes"] if n["code"] == code)


FORMAL = "FTC-FINITE-CYCLIC-PONTRYAGIN-DUALITY"
ANCHORED = "FTC-DISCRETIZATION-DEFECT-CARRIERS"


class EvidenceClass(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.canonical = json.loads((ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))

    def setUp(self):
        self.data = copy.deepcopy(self.canonical)

    def refused(self, mutate, pattern):
        # the schema names the defect, and the validator refuses the DAG (for some defects an
        # earlier structural check of the validator fires first; either refusal is a refusal)
        mutate(self.data)
        problems = "; ".join(p for n in self.data["nodes"] for p in ec.evidence_class_problems(n, ROOT))
        self.assertRegex(problems, pattern)
        with self.assertRaises(ValueError):
            validator.validate_dag_data(self.data, root=ROOT)

    def test_canonical_classes_are_witnessed(self):
        classes = {}
        for n in self.data["nodes"]:
            if "evidence_class" in n:
                self.assertEqual(ec.evidence_class_problems(n, ROOT), [], n["id"])
                classes[n["code"]] = n["evidence_class"]
        self.assertEqual(sorted(set(classes.values())), sorted(ec.ALLOWED))
        self.assertEqual(classes[FORMAL], ec.FORMALLY_CORRESPONDENT)
        self.assertEqual(classes[ANCHORED], ec.LEAN_ANCHORED_COMPUTATIONAL_CHECK)

    def test_unknown_class_refused(self):
        self.refused(lambda d: node(d, FORMAL).update(evidence_class="VERIFIED_BY_INSPECTION"), "not one of")

    def test_anchored_check_cannot_promote_itself(self):
        # the claim rests on scripts/check_ftc_discretization_defect.py: not the Lean statement
        self.refused(lambda d: node(d, ANCHORED).update(evidence_class=ec.FORMALLY_CORRESPONDENT),
                     "rests on computational checks")

    def test_class_on_owed_node_refused(self):
        def mutate(d):
            owed = next(n for n in d["nodes"] if n["bucket"] == "OWED")
            owed["evidence_class"] = ec.FORMALLY_CORRESPONDENT
        self.refused(mutate, "only for DERIVED")

    def test_missing_receipt_refused(self):
        self.refused(lambda d: node(d, FORMAL)["artifacts"].update(receipt_json="docs/no_such_receipt.json"),
                     "does not exist")

    def test_receipt_for_another_file_refused(self):
        other = node(self.canonical, "FTC-EXACT-CHARACTER-ORTHOGONALITY")["artifacts"]["receipt_json"]
        self.refused(lambda d: node(d, FORMAL)["artifacts"].update(receipt_json=other), "is for")

    def test_theorem_outside_receipt_refused(self):
        self.refused(lambda d: node(d, FORMAL)["artifacts"]["lean_theorems"].append("no_such_theorem"),
                     "not in the receipt census")

    def test_no_lean_theorems_refused(self):
        self.refused(lambda d: node(d, FORMAL)["artifacts"].update(lean_theorems=[]), "at least one Lean theorem")

    def test_anchored_without_computation_refused(self):
        def mutate(d):
            a = node(d, ANCHORED)["artifacts"]
            a["python_checks"] = [c for c in a["python_checks"] if not ec.computational_checks({"artifacts": {"python_checks": [c]}})]
        self.refused(mutate, "needs a computational check")

    def test_generator_refuses_unwitnessed_class(self):
        n = copy.deepcopy(node(self.canonical, ANCHORED))
        n["evidence_class"] = ec.FORMALLY_CORRESPONDENT
        with self.assertRaises(ValueError):
            ec.validated_evidence_class(n, ROOT)
        self.assertIsNone(ec.validated_evidence_class({"id": "X", "bucket": "DERIVED"}, ROOT))
        gen = (ROOT / "scripts/generate_tripartite_correspondence_audit.py").read_text(encoding="utf-8")
        self.assertIn("validated_evidence_class(n, ROOT)", gen)
        self.assertNotIn('audited_node["evidence_class"] = n["evidence_class"]', gen)


if __name__ == "__main__":
    unittest.main()
