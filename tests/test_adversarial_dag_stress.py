"""Empirical Adversarial DAG Stress Test Suite for Milestone M4 Challenger.

Conducts independent, adversarial stress-testing of DAG mutation resilience in omega_codex:
1. Multi-node cycles across 3+ layers (Layer 1 -> Layer 4 -> Layer 6 -> Layer 1, etc.).
2. Cross-bucket cycles (DERIVED <-> OWED, DERIVED -> IMAGINED -> DERIVED, intra-IMAGINED 3-cycles).
3. Self-loops on DERIVED, OWED, and IMAGINED nodes.
4. Adversarial admission edge tampering:
   - Duplicate requires_admission and derives edges.
   - Provider swapping in admissions_catalog and defines_admissions.
   - Partial bridge debt removal (edge drop vs token drop).
   - Stealth debt stripping on conditional derivations.
5. Census counter tampering (OWED, IMAGINED, Lean inventory theorem count).
6. Harness state restoration audit: deep equality check against canonical data and on-disk immutability.
"""
from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("dag_validator", ROOT / "scripts/validate_derivation_dag.py")
validator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(validator)


class AdversarialDagStressBase(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.dag_path = ROOT / "dag/derivation_dag.json"
        cls.canonical_disk_sha = hashlib.sha256(cls.dag_path.read_bytes()).hexdigest()

    def setUp(self) -> None:
        self.canonical_data = json.loads(self.dag_path.read_text(encoding="utf-8"))
        self.data = copy.deepcopy(self.canonical_data)

    def assert_adversarial_break_and_recover(
        self, mutate_fn, revert_fn, exc_regex: str, exc_type: type[Exception] = ValueError
    ) -> None:
        """Adversarial break-and-recover asserting failure, recovery, and exact deep equality."""
        baseline = validator.validate_dag_data(self.data, root=ROOT)
        self.assertTrue(baseline["valid"])

        mutate_fn(self.data)
        with self.assertRaisesRegex(exc_type, exc_regex):
            validator.validate_dag_data(self.data, root=ROOT)

        revert_fn(self.data)
        recovered = validator.validate_dag_data(self.data, root=ROOT)
        self.assertTrue(recovered["valid"])
        self.assertEqual(recovered["total_nodes"], 477)
        self.assertEqual(recovered["total_edges"], 1481)
        self.assertEqual(recovered["requires_admission_edges"], 595)
        self.assertEqual(recovered["bucket_counts"], {"DERIVED": 402, "OWED": 65, "IMAGINED": 10})
        # Exact deep equality audit: data must be identical to canonical
        self.assertEqual(self.data, self.canonical_data)


class AdversarialMultiLayerCycleTests(AdversarialDagStressBase):
    def test_cycle_across_three_layers_fails_and_recovers(self) -> None:
        """Cycle spanning Layer 1 (DER-01) -> Layer 4 (DER-53) -> Layer 6 (DER-75) -> Layer 1."""
        edge = {
            "from": "DER-75",
            "to": "DER-01",
            "kind": "derives",
            "note": "Adversarial 3-layer cycle back-edge from Layer 6 to Layer 1.",
        }
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Cycle detected in derivation DAG involving nodes:.*DER-01.*DER-75",
        )

    def test_cycle_across_four_layers_fails_and_recovers(self) -> None:
        """Cycle spanning Layer 1 (DER-01) -> Layer 2 (DER-14) -> Layer 5 (DER-48) -> Layer 6 (DER-49) -> Layer 1."""
        edge = {
            "from": "DER-49",
            "to": "DER-01",
            "kind": "derives",
            "note": "Adversarial 4-layer cycle back-edge from DER-49 to DER-01.",
        }
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Cycle detected in derivation DAG involving nodes:.*DER-01.*DER-49",
        )

    def test_deep_six_node_cycle_fails_and_recovers(self) -> None:
        """Cycle traversing DER-01 -> DER-02 -> DER-04 -> DER-06 -> DER-12 -> DER-49 -> DER-01."""
        edge = {
            "from": "DER-49",
            "to": "DER-01",
            "kind": "derives",
            "note": "Adversarial deep 6-node cycle back-edge.",
        }
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Cycle detected in derivation DAG involving nodes:.*DER-01.*DER-02.*DER-12.*DER-49",
        )


class AdversarialCrossBucketCycleTests(AdversarialDagStressBase):
    def test_two_node_cross_bucket_cycle_owed_derived_fails(self) -> None:
        """OWE-01 -> DER-01 exists. Adding DER-01 -> OWE-01 creates cross-bucket 2-node cycle."""
        edge = {
            "from": "DER-01",
            "to": "OWE-01",
            "kind": "motivates_bridge",
            "note": "Adversarial cross-bucket back-edge from DERIVED to OWED provider.",
        }
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Cycle detected in derivation DAG involving nodes:.*DER-01.*OWE-01",
        )

    def test_multi_hop_cross_bucket_cycle_fails(self) -> None:
        """OWE-03 -> DER-01 -> DER-12 -> OWE-12 -> OWE-03 creates a 4-node cross-bucket cycle."""
        edge = {
            "from": "OWE-12",
            "to": "OWE-03",
            "kind": "motivates_bridge",
            "note": "Adversarial cross-bucket cycle link between bridge nodes.",
        }
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Cycle detected in derivation DAG involving nodes:.*DER-12.*OWE-03.*OWE-12",
        )

    def test_epistemic_ordering_preempts_imagined_cycle(self) -> None:
        """Adding IMG-01 -> DER-75 fails at epistemic ordering before cycle check."""
        edge = {
            "from": "IMG-01",
            "to": "DER-75",
            "kind": "derives",
            "note": "Adversarial illegal dependence of DERIVED on IMAGINED.",
        }
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Epistemic ordering violation: DERIVED node DER-75 cannot depend on IMAGINED node IMG-01",
        )

    def test_three_node_cycle_within_imagined_bucket_fails(self) -> None:
        """3-node cycle entirely inside IMAGINED: IMG-01 -> IMG-02 -> IMG-03 -> IMG-01."""
        e1 = {"from": "IMG-01", "to": "IMG-02", "kind": "extends_to", "note": "Link 1."}
        e2 = {"from": "IMG-02", "to": "IMG-03", "kind": "extends_to", "note": "Link 2."}
        e3 = {"from": "IMG-03", "to": "IMG-01", "kind": "extends_to", "note": "Link 3."}

        def mut(d: dict) -> None:
            d["edges"].extend([e1, e2, e3])

        def rev(d: dict) -> None:
            for _ in range(3):
                d["edges"].pop()

        self.assert_adversarial_break_and_recover(
            mut,
            rev,
            r"Cycle detected in derivation DAG involving nodes:.*IMG-01.*IMG-02.*IMG-03",
        )


class AdversarialSelfLoopTests(AdversarialDagStressBase):
    def test_self_loop_on_derived_node_fails(self) -> None:
        edge = {"from": "DER-57", "to": "DER-57", "kind": "derives", "note": "Self-loop on DER-57."}
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Self-loop on node 'DER-57' is forbidden",
        )

    def test_self_loop_on_owed_node_fails(self) -> None:
        edge = {"from": "OWE-01", "to": "OWE-01", "kind": "motivates_bridge", "note": "Self-loop on OWE-01."}
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Self-loop on node 'OWE-01' is forbidden",
        )

    def test_self_loop_on_imagined_node_fails(self) -> None:
        edge = {"from": "IMG-05", "to": "IMG-05", "kind": "extends_to", "note": "Self-loop on IMG-05."}
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Self-loop on node 'IMG-05' is forbidden",
        )


class AdversarialAdmissionTamperingTests(AdversarialDagStressBase):
    def test_duplicate_requires_admission_edge_fails(self) -> None:
        """Adding a duplicate requires_admission edge between existing nodes fails."""
        edge = {
            "from": "OWE-01",
            "to": "DER-01",
            "kind": "requires_admission",
            "note": "Duplicate requires_admission edge.",
        }
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Duplicate edge \('OWE-01', 'DER-01'\)",
        )

    def test_duplicate_derives_edge_fails(self) -> None:
        """Adding a duplicate derives edge fails."""
        edge = {
            "from": "DER-01",
            "to": "DER-02",
            "kind": "derives",
            "note": "Duplicate derives edge.",
        }
        self.assert_adversarial_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Duplicate edge \('DER-01', 'DER-02'\)",
        )

    def test_swap_provider_nodes_in_catalog_fails(self) -> None:
        """Swapping provider nodes in admissions_catalog violates defines_admissions."""
        saved_s1 = []
        saved_s2 = []

        def mut(d: dict) -> None:
            saved_s1.append(d["admissions_catalog"]["S1_off_diagonal_pair_witness"])
            saved_s2.append(d["admissions_catalog"]["S2_symmetric_closure"])
            d["admissions_catalog"]["S1_off_diagonal_pair_witness"] = "OWE-03"
            d["admissions_catalog"]["S2_symmetric_closure"] = "OWE-02"

        def rev(d: dict) -> None:
            d["admissions_catalog"]["S1_off_diagonal_pair_witness"] = saved_s1.pop()
            d["admissions_catalog"]["S2_symmetric_closure"] = saved_s2.pop()

        self.assert_adversarial_break_and_recover(
            mut,
            rev,
            r"Admission 'S1_off_diagonal_pair_witness' mapped to 'OWE-03' in admissions_catalog is not listed in OWE-03\.defines_admissions",
        )

    def test_swap_providers_in_both_catalog_and_defines_fails_downstream_edges(self) -> None:
        """Swapping S1 and S2 in both catalog and defines_admissions causes downstream edge mismatch."""
        def mut(d: dict) -> None:
            d["admissions_catalog"]["S1_off_diagonal_pair_witness"] = "OWE-03"
            d["admissions_catalog"]["S2_symmetric_closure"] = "OWE-02"
            for n in d["nodes"]:
                if n["id"] == "OWE-02":
                    n["defines_admissions"] = ["S2_symmetric_closure"]
                elif n["id"] == "OWE-03":
                    n["defines_admissions"] = [
                        "S1_off_diagonal_pair_witness",
                        "S3_endomorphism_composition",
                        "S4_retention_state_bit",
                        "S5_additive_cost_target",
                    ]

        def rev(d: dict) -> None:
            d["admissions_catalog"]["S1_off_diagonal_pair_witness"] = "OWE-02"
            d["admissions_catalog"]["S2_symmetric_closure"] = "OWE-03"
            for n in d["nodes"]:
                if n["id"] == "OWE-02":
                    n["defines_admissions"] = ["S1_off_diagonal_pair_witness"]
                elif n["id"] == "OWE-03":
                    n["defines_admissions"] = [
                        "S2_symmetric_closure",
                        "S3_endomorphism_composition",
                        "S4_retention_state_bit",
                        "S5_additive_cost_target",
                    ]

        self.assert_adversarial_break_and_recover(
            mut,
            rev,
            r"Node OWE-02 is missing required 'requires_admission' edge\(s\) from OWED provider\(s\): \['OWE-03'\]",
        )

    def test_partial_bridge_debt_token_drop_on_multi_debt_node_fails(self) -> None:
        """DER-23 requires OWE-07 and OWE-13. Dropping OWE-07 admission token while edge remains fails."""
        adm_token = "operational_witness_acquisition_invocation_admission"
        saved_list = []

        def mut(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-23":
                    saved_list.append(list(n["unpriced_inputs_or_admissions"]))
                    n["unpriced_inputs_or_admissions"].remove(adm_token)
                    break

        def rev(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-23":
                    n["unpriced_inputs_or_admissions"] = saved_list.pop()
                    break

        self.assert_adversarial_break_and_recover(
            mut,
            rev,
            r"Node DER-23 has 'requires_admission' edge\(s\) from \['OWE-07'\] not matching its declared unpriced_inputs_or_admissions",
        )

    def test_stealth_debt_stripping_on_conditional_derivation_fails(self) -> None:
        """Stripping OWE-12 token AND edge from DER-12 fails DERIVED_CONDITIONALLY constraint."""
        adm_token = "wdp_ch01_d03_full_represented_world_bridge_admission"
        saved_edge = []

        def mut(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-12":
                    n["unpriced_inputs_or_admissions"].remove(adm_token)
                    break
            idx = [i for i, e in enumerate(d["edges"]) if e["from"] == "OWE-12" and e["to"] == "DER-12"][0]
            saved_edge.append((idx, d["edges"].pop(idx)))

        def rev(d: dict) -> None:
            idx, edge = saved_edge.pop()
            d["edges"].insert(idx, edge)
            for n in d["nodes"]:
                if n["id"] == "DER-12":
                    n["unpriced_inputs_or_admissions"].append(adm_token)
                    break

        self.assert_adversarial_break_and_recover(
            mut,
            rev,
            r"DERIVED_CONDITIONALLY node DER-12 must depend on at least one OWED OPEN_PROOF_OBLIGATION bridge node",
        )


class AdversarialCensusAndStatusTests(AdversarialDagStressBase):
    def test_owed_bucket_count_tampering_fails(self) -> None:
        """Declared OWED bucket count 11 vs actual 12 fails."""
        saved: list[int] = []

        def mut(d: dict) -> None:
            saved.append(d["buckets"]["OWED"]["count"])
            d["buckets"]["OWED"]["count"] = 11

        def rev(d: dict) -> None:
            d["buckets"]["OWED"]["count"] = saved.pop()

        self.assert_adversarial_break_and_recover(
            mut,
            rev,
            r"Bucket count mismatch for OWED: declared=11, actual=65",
        )

    def test_imagined_bucket_count_tampering_fails(self) -> None:
        """Declared IMAGINED bucket count 9 vs actual 10 fails."""
        saved: list[int] = []

        def mut(d: dict) -> None:
            saved.append(d["buckets"]["IMAGINED"]["count"])
            d["buckets"]["IMAGINED"]["count"] = 9

        def rev(d: dict) -> None:
            d["buckets"]["IMAGINED"]["count"] = saved.pop()

        self.assert_adversarial_break_and_recover(
            mut,
            rev,
            r"Bucket count mismatch for IMAGINED: declared=9, actual=10",
        )

    def test_lean_inventory_theorems_checked_tampering_fails(self) -> None:
        """Tampering theorems_checked in lean_inventory entry fails against receipt."""
        saved: list[int] = []

        def mut(d: dict) -> None:
            saved.append(d["lean_inventory"][0]["theorems_checked"])
            d["lean_inventory"][0]["theorems_checked"] = 999

        def rev(d: dict) -> None:
            d["lean_inventory"][0]["theorems_checked"] = saved.pop()

        self.assert_adversarial_break_and_recover(
            mut,
            rev,
            r"Theorem count mismatch for .*: inventory=999, receipt=\d+",
        )


class AdversarialHarnessIntegrityTests(AdversarialDagStressBase):
    def test_disk_file_integrity_not_corrupted_by_mutations(self) -> None:
        """The on-disk derivation_dag.json file must remain strictly uncorrupted and identical to canonical SHA-256."""
        current_sha = hashlib.sha256(self.dag_path.read_bytes()).hexdigest()
        self.assertEqual(current_sha, self.canonical_disk_sha)

    def test_harness_isolation_ensures_no_mutation_leak(self) -> None:
        """Mutating self.data without revert does not affect self.canonical_data."""
        self.data["nodes"][0]["title"] = "Corrupted title"
        self.assertNotEqual(self.data["nodes"][0]["title"], self.canonical_data["nodes"][0]["title"])
        # Re-reading in a fresh test instance restores cleanly
        fresh_data = json.loads(self.dag_path.read_text(encoding="utf-8"))
        self.assertEqual(fresh_data, self.canonical_data)


if __name__ == "__main__":
    unittest.main()
