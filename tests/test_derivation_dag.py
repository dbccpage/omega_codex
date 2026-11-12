"""Unit and negative-mutation tests for dag/derivation_dag.json and scripts/validate_derivation_dag.py."""
from __future__ import annotations

import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("dag_validator", ROOT / "scripts/validate_derivation_dag.py")
validator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(validator)


class DerivationDagTests(unittest.TestCase):
    def setUp(self) -> None:
        self.dag_path = ROOT / "dag/derivation_dag.json"
        self.data = json.loads(self.dag_path.read_text(encoding="utf-8"))

    def test_canonical_dag_validates(self) -> None:
        summary = validator.validate_dag_data(self.data, root=ROOT)
        self.assertTrue(summary["valid"])
        self.assertEqual(summary["total_nodes"], 480)
        self.assertEqual(summary["total_edges"], 1523)
        self.assertEqual(summary["requires_admission_edges"], 600)
        self.assertEqual(summary["bucket_counts"], {"DERIVED": 407, "OWED": 63, "IMAGINED": 10})
        self.assertEqual(summary["lean_modules_verified"], 294)
        self.assertEqual(summary["total_lean_theorems"], 8676)

    def test_claim_hygiene_violations_fail_closed(self) -> None:
        for bad_word in (
            "proves",
            "prove",
            "proved",
            "proving",
            "guarantees",
            "impossible",
            "universal",
            "obviously",
            "metaphysics",
            "ontology",
        ):
            with self.subTest(bad_word=bad_word):
                mutated = copy.deepcopy(self.data)
                mutated["nodes"][0]["statement"] = f"This node {bad_word} the result."
                with self.assertRaisesRegex(ValueError, "Claim Hygiene forbidden term"):
                    validator.validate_dag_data(mutated, root=ROOT)

    def test_dangling_node_id_reference_in_statement_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-19":
                node["statement"] += " Still tracked in OWE-11."
                break
        with self.assertRaisesRegex(ValueError, "Dangling node reference 'OWE-11'"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_three_digit_node_references_are_validated(self) -> None:
        valid_ids = {node["id"] for node in self.data["nodes"]}
        validator.check_node_id_references("Uses DER-100 and DER-113.", valid_ids, "fixture")
        for ref in ("DER-999", "OWE-100", "IMG-100", "DER-1000"):
            with self.subTest(ref=ref):
                with self.assertRaisesRegex(ValueError, "Dangling node reference"):
                    validator.check_node_id_references(f"Uses {ref}.", valid_ids, "fixture")
        validator.check_node_id_references("formerly DER-999", valid_ids, "fixture")

    def test_missing_theorem_in_receipt_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-01":
                node["artifacts"]["lean_theorems"].append("nonexistent_theorem_xyz")
                break
        with self.assertRaisesRegex(ValueError, "not found in"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_unreferenced_theorem_in_module_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-01":
                node["artifacts"]["lean_theorems"] = node["artifacts"]["lean_theorems"][1:]
                break
        with self.assertRaisesRegex(ValueError, "unreferenced theorem"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_missing_research_map_ref_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            node["research_map_refs"] = [r for r in node["research_map_refs"] if r != "N21"]
            if not node["research_map_refs"]:
                node["research_map_refs"] = ["N22"]
        with self.assertRaisesRegex(ValueError, "missing required research_map/OQ/RT references"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_missing_artifact_files_fail_closed(self) -> None:
        for field, bad_val in (
            ("lean_file", "lean4/NonExistent.lean"),
            ("python_checks", ["scripts/nonexistent_check.py"]),
            ("doc_refs", ["docs/nonexistent_doc.md"]),
        ):
            with self.subTest(field=field):
                mutated = copy.deepcopy(self.data)
                for node in mutated["nodes"]:
                    if node["id"] == "DER-01":
                        node["artifacts"][field] = bad_val
                        break
                with self.assertRaisesRegex(ValueError, "references missing"):
                    validator.validate_dag_data(mutated, root=ROOT)

    def test_wrong_existing_lean_file_fails_closed(self) -> None:
        """Codex reproducer #1: changing DER-01 lean_file to another existing Lean file must fail closed."""
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-01":
                node["artifacts"]["lean_file"] = "lean4/InternalMetatheory.lean"
                break
        with self.assertRaisesRegex(ValueError, "Lean source/receipt binding mismatch"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_wrong_lean_module_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-01":
                node["artifacts"]["lean_module"] = "InternalMetatheory"
                break
        with self.assertRaisesRegex(ValueError, "lean_module 'InternalMetatheory' does not match 'PrimitiveDifference'"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_missing_lean_module_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-01":
                node["artifacts"].pop("lean_module", None)
                break
        with self.assertRaisesRegex(ValueError, "lean_module None does not match 'PrimitiveDifference'"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_derived_without_s0_host_admission_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-01":
                node["unpriced_inputs_or_admissions"] = ["S1_off_diagonal_pair_witness"]
                break
        with self.assertRaisesRegex(ValueError, "DERIVED node DER-01 must declare 'S0_lean_core_host'"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_derived_conditionally_without_bridge_provider_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-12":
                node["unpriced_inputs_or_admissions"] = [
                    "S0_lean_core_host",
                    "S4_retention_state_bit",
                    "S5_additive_cost_target",
                ]
                break
        mutated["edges"] = [
            e
            for e in mutated["edges"]
            if not (e["from"] == "OWE-12" and e["to"] == "DER-12" and e["kind"] == "requires_admission")
        ]
        with self.assertRaisesRegex(ValueError, "DERIVED_CONDITIONALLY node DER-12 must depend on at least one OWED OPEN_PROOF_OBLIGATION"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_removing_all_requires_admission_edges_fails_closed(self) -> None:
        """Codex reproducer #2: removing all requires_admission edges must fail closed."""
        mutated = copy.deepcopy(self.data)
        mutated["edges"] = [e for e in mutated["edges"] if e["kind"] != "requires_admission"]
        with self.assertRaisesRegex(ValueError, "missing required 'requires_admission' edge"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_removing_single_requires_admission_edge_with_compensating_edge_fails_closed(self) -> None:
        """Removing one required admission edge must fail even if an unrelated edge preserves total edge count."""
        mutated = copy.deepcopy(self.data)
        mutated["edges"] = [
            e
            for e in mutated["edges"]
            if not (e["from"] == "OWE-01" and e["to"] == "DER-01" and e["kind"] == "requires_admission")
        ]
        mutated["edges"].append({
            "from": "DER-01",
            "to": "DER-05",
            "kind": "derives",
            "note": "Unrelated compensating edge preserving total edge count.",
        })
        self.assertEqual(len(mutated["edges"]), len(self.data["edges"]))
        with self.assertRaisesRegex(ValueError, "missing required 'requires_admission' edge"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_unresolved_admission_identifier_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-01":
                node["unpriced_inputs_or_admissions"].append("unknown_admission_xyz")
                break
        with self.assertRaisesRegex(ValueError, "unresolved admission identifier"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_derived_node_without_executable_artifacts_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        for node in mutated["nodes"]:
            if node["id"] == "DER-01":
                node["artifacts"] = {"doc_refs": ["docs/research_map.md"]}
                break
        with self.assertRaisesRegex(ValueError, "DERIVED node DER-01 must bind to"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_bucket_count_mismatch_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        mutated["buckets"]["DERIVED"]["count"] = 999
        with self.assertRaisesRegex(ValueError, "Bucket count mismatch"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_cycle_detection_fails_closed(self) -> None:
        mutated = copy.deepcopy(self.data)
        mutated["edges"].append({
            "from": "DER-02",
            "to": "DER-01",
            "kind": "derives",
            "note": "Artificial reverse edge creating a cycle.",
        })
        with self.assertRaisesRegex(ValueError, "Cycle detected"):
            validator.validate_dag_data(mutated, root=ROOT)

    def test_self_loop_and_duplicate_edge_fail_closed(self) -> None:
        loop_mut = copy.deepcopy(self.data)
        loop_mut["edges"].append({
            "from": "DER-01",
            "to": "DER-01",
            "kind": "derives",
            "note": "Self loop.",
        })
        with self.assertRaisesRegex(ValueError, "Self-loop"):
            validator.validate_dag_data(loop_mut, root=ROOT)

        dup_mut = copy.deepcopy(self.data)
        dup_mut["edges"].append(copy.deepcopy(dup_mut["edges"][0]))
        with self.assertRaisesRegex(ValueError, "Duplicate edge"):
            validator.validate_dag_data(dup_mut, root=ROOT)

    def test_epistemic_ordering_violations_fail_closed(self) -> None:
        imagined_to_derived = copy.deepcopy(self.data)
        imagined_to_derived["edges"].append({
            "from": "IMG-01",
            "to": "DER-13",
            "kind": "extends_to",
            "note": "Invalid dependency of derived node on imagined node.",
        })
        with self.assertRaisesRegex(ValueError, "Epistemic ordering violation"):
            validator.validate_dag_data(imagined_to_derived, root=ROOT)

        imagined_to_owed = copy.deepcopy(self.data)
        imagined_to_owed["edges"].append({
            "from": "IMG-01",
            "to": "OWE-09",
            "kind": "motivates_bridge",
            "note": "Invalid dependency of owed node on imagined node.",
        })
        with self.assertRaisesRegex(ValueError, "Epistemic ordering violation"):
            validator.validate_dag_data(imagined_to_owed, root=ROOT)

        owed_wrong_kind = copy.deepcopy(self.data)
        for edge in owed_wrong_kind["edges"]:
            if edge["from"] == "OWE-01" and edge["to"] == "DER-01":
                edge["kind"] = "derives"
                break
        with self.assertRaisesRegex(ValueError, "must have kind 'requires_admission'"):
            validator.validate_dag_data(owed_wrong_kind, root=ROOT)

    def test_tfq_0609_conditional_short_time_bound_binding(self) -> None:
        node = next(n for n in self.data["nodes"] if n["id"] == "TFQ-0609")
        for thm in (
            "short_time_two_site_defect_lower_bound",
            "short_time_two_site_defect_positive_window",
            "leibniz_correlation_second_deriv_bound",
            "hamiltonian_taylor_remainder_norm_bound",
            "hamiltonian_model_discharges_remainder_envelope",
            "hamiltonian_trace_defect_lower_bound",
            "hamiltonian_trace_defect_positive_window",
            "concrete_commutators_non_zero",
            "concrete_hamiltonian_defect_certified",
            "norm1_kron",
            "partialTrace_kron_unit_trace",
            "correlationDefectOp_kron_unit_trace",
            "concrete_4x4_kronecker_partial_trace_witness",
            "concrete_4x4_hamiltonian_defect_certified",
            "nSitePartialTraceExceptPair_unit_trace",
            "nSiteCorrelationDefect_unit_trace",
            "norm1_partialTraceExceptPair_le",
            "partialTraceExceptPair_kron3_unit_trace",
            "edge_degree_eq_vertex_degree_sum_sub_two",
            "graph_degree_factor_eq_two_mul_deg_sub_two",
            "multi_edge_adjacent_commutator_degree_factor_bound",
            "concrete_8x8_multi_edge_partial_trace_and_degree_witness",
            "concrete_8x8_multi_edge_defect_certified",
        ):
            self.assertIn(thm, node["lean_theorems"])
        self.assertIn("hamiltonian_model_discharges_remainder_envelope", node["statement"])
        self.assertIn("hamiltonian_trace_defect_lower_bound", node["statement"])
        self.assertIn("concrete_hamiltonian_defect_certified", node["statement"])
        self.assertIn("partialTrace_kron_unit_trace", node["statement"])
        self.assertIn("concrete_4x4_hamiltonian_defect_certified", node["statement"])

    def test_ci_workflow_runs_code_python_tests_and_rejects_failures(self) -> None:
        import subprocess
        import sys

        wf = (ROOT / ".github/workflows/verify-genesis.yml").read_text(encoding="utf-8")
        self.assertIn("pytest code/python/tests", wf)

        probe = ROOT / "code/python/tests/unit/test_ci_failure_probe_tmp.py"
        try:
            probe.write_text("def test_deliberate_failure():\n    assert False\n", encoding="utf-8")
            res = subprocess.run(
                [sys.executable, "-m", "pytest", str(probe)],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            self.assertNotEqual(res.returncode, 0)
        finally:
            probe.unlink(missing_ok=True)

    def test_wdp_derivation_papers_audit_and_negative_controls(self) -> None:
        audit_spec = importlib.util.spec_from_file_location(
            "audit_wdp_papers", ROOT / "scripts/audit_wdp_derivation_papers.py"
        )
        audit_mod = importlib.util.module_from_spec(audit_spec)
        audit_spec.loader.exec_module(audit_mod)

        self.assertEqual(audit_mod.audit_papers(ROOT), 0)

        dag_nodes_by_id = {n["id"]: n for n in self.data["nodes"]}
        tfq_0702_path = (
            ROOT
            / "dag/derivations/06_wdp/tfq_0702_witnessed_reasoning_horn_closure_completeness_and_soundness.md"
        )
        tfq_0702_text = tfq_0702_path.read_text(encoding="utf-8")

        # Negative control 1: generic wdp/core.py fallback on non-core module must be rejected
        bad_fallback = tfq_0702_text.replace(
            'python_oracle: "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py"',
            'python_oracle: "code/python/src/wdp/core.py"',
        )
        errs_fallback, _ = audit_mod.audit_single_paper_text(
            tfq_0702_path.name, bad_fallback, dag_nodes_by_id, root=ROOT
        )
        self.assertTrue(
            any("Generic fallback python_oracle" in e for e in errs_fallback),
            f"Expected generic fallback error, got {errs_fallback}",
        )

        # Negative control 2: mismatched test_tiers.unit that does not reference python_oracle must be rejected
        bad_unit = tfq_0702_text.replace(
            'unit: "code/python/tests/unit/test_standalone_calculi_unit.py"',
            'unit: "code/python/tests/unit/test_po_core_unit.py"',
        )
        errs_unit, _ = audit_mod.audit_single_paper_text(
            tfq_0702_path.name, bad_unit, dag_nodes_by_id, root=ROOT
        )
        self.assertTrue(
            any("does not import or reference declared python_oracle" in e for e in errs_unit),
            f"Expected unit-to-oracle reference error, got {errs_unit}",
        )

        # Negative control 3: DER-20 (lean_module=null in DAG) claiming a Lean module must be rejected
        der_20_path = ROOT / "dag/derivations/01_pregenesis/der_20_evidence_seed_audit_baseline.md"
        der_20_text = der_20_path.read_text(encoding="utf-8")
        bad_der20 = der_20_text.replace(
            'lean_module: "NONE"\nlean_theorems: []',
            'lean_module: "WitnessedDifference.Core"\nlean_theorems:\n  - "WitnessedDifference.Carrier"',
        )
        errs_der20, _ = audit_mod.audit_single_paper_text(
            der_20_path.name, bad_der20, dag_nodes_by_id, root=ROOT
        )
        self.assertTrue(
            any("lean_module=null" in e for e in errs_der20),
            f"Expected lean_module=null mismatch error for DER-20, got {errs_der20}",
        )


if __name__ == "__main__":
    unittest.main()
