"""Adversarial DAG structural mutation and recovery verification suite.

Covers Feature 10 (Milestone 4):
- Kahn's algorithm cycle injection and cycle node reporting across multiple depths.
- Admission edge dropping, compensating edge spoofing, unpriced debt injection, and admissions catalog tampering.
- Missing parent and child node referencing and dangling node ID text references.
- Bucket label tampering, epistemic ordering violations, and bridge obligation status tampering.
- Junction resilience, open bridge obligation protection (Requirement R4), and preservation of all 184 admission edges.
"""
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


class DagMutationAndRecoveryBase(unittest.TestCase):
    def setUp(self) -> None:
        self.dag_path = ROOT / "dag/derivation_dag.json"
        self.canonical_data = json.loads(self.dag_path.read_text(encoding="utf-8"))
        self.data = copy.deepcopy(self.canonical_data)

    def assert_break_and_recover(
        self, mutate_fn, revert_fn, exc_regex: str, exc_type: type[Exception] = ValueError
    ) -> None:
        """Verify baseline valid, verify mutation fails closed, verify recovery restores validity."""
        baseline = validator.validate_dag_data(self.data, root=ROOT)
        self.assertTrue(baseline["valid"])

        mutate_fn(self.data)
        with self.assertRaisesRegex(exc_type, exc_regex):
            validator.validate_dag_data(self.data, root=ROOT)

        revert_fn(self.data)
        recovered = validator.validate_dag_data(self.data, root=ROOT)
        self.assertTrue(recovered["valid"])
        self.assertEqual(recovered["total_nodes"], 448)
        self.assertEqual(recovered["total_edges"], 1355)
        self.assertEqual(recovered["requires_admission_edges"], 566)
        self.assertEqual(recovered["bucket_counts"], {"DERIVED": 376, "OWED": 62, "IMAGINED": 10})


class DagAcyclicityMutationTests(DagMutationAndRecoveryBase):
    def test_cycle_injection_2node_fails_and_recovers(self) -> None:
        """Adding a reverse edge between DER-01 and DER-02 creates a 2-node cycle."""
        edge = {
            "from": "DER-02",
            "to": "DER-01",
            "kind": "derives",
            "note": "Artificial 2-node cycle back-edge.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Cycle detected in derivation DAG involving nodes:.*DER-01.*DER-02",
        )

    def test_cycle_injection_multihop_fails_and_recovers(self) -> None:
        """Adding a back-edge from DER-06 to DER-01 creates a 5-node cycle."""
        edge = {
            "from": "DER-06",
            "to": "DER-01",
            "kind": "derives",
            "note": "Artificial multi-hop cycle back-edge.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Cycle detected in derivation DAG involving nodes:.*DER-01.*DER-06",
        )

    def test_cycle_injection_layer6_cross_depth_fails_and_recovers(self) -> None:
        """Adding a back-edge from DER-57 to parent DER-42 creates a cross-depth cycle."""
        edge = {
            "from": "DER-57",
            "to": "DER-42",
            "kind": "derives",
            "note": "Artificial Layer 6 cross-depth back-edge.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Cycle detected in derivation DAG involving nodes:.*DER-42.*DER-57",
        )

    def test_cycle_injection_layer4_to_layer6_fails_and_recovers(self) -> None:
        """Adding a back-edge from DER-74 to ancestor DER-53 creates a cycle across layers."""
        edge = {
            "from": "DER-74",
            "to": "DER-53",
            "kind": "derives",
            "note": "Artificial Layer 4-6 cycle back-edge.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Cycle detected in derivation DAG involving nodes:.*DER-53.*DER-74",
        )

    def test_cycle_injection_terminal_sinks_fails_and_recovers(self) -> None:
        """Creating a cycle between terminal imagined sink nodes reports exactly those nodes."""
        e1 = {"from": "IMG-09", "to": "IMG-10", "kind": "extends_to", "note": "Forward link."}
        e2 = {"from": "IMG-10", "to": "IMG-09", "kind": "extends_to", "note": "Backward link."}
        self.assert_break_and_recover(
            lambda d: (d["edges"].append(e1), d["edges"].append(e2)),
            lambda d: (d["edges"].pop(), d["edges"].pop()),
            r"Cycle detected in derivation DAG involving nodes: \['IMG-09', 'IMG-10'\]",
        )

    def test_self_loop_fails_and_recovers(self) -> None:
        """Self-loops are rejected prior to Kahn traversal."""
        edge = {"from": "DER-01", "to": "DER-01", "kind": "derives", "note": "Self loop."}
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Self-loop on node 'DER-01' is forbidden",
        )


class DagAdmissionEdgeMutationTests(DagMutationAndRecoveryBase):
    def test_admission_edge_drop_s0_host_fails_and_recovers(self) -> None:
        """Dropping a required S0 host admission edge triggers provider mismatch."""
        saved: list[tuple[int, dict]] = []

        def mut(d: dict) -> None:
            idx = [i for i, e in enumerate(d["edges"]) if e["from"] == "OWE-01" and e["to"] == "DER-01"][0]
            saved.append((idx, d["edges"].pop(idx)))

        def rev(d: dict) -> None:
            idx, edge = saved.pop()
            d["edges"].insert(idx, edge)

        self.assert_break_and_recover(
            mut,
            rev,
            r"Node DER-01 is missing required 'requires_admission' edge\(s\) from OWED provider\(s\): \['OWE-01'\]",
        )

    def test_admission_edge_drop_bridge_debts_fails_and_recovers(self) -> None:
        """Dropping any required bridge admission edge fails closed citing the exact missing bridge provider."""
        bridge_cases = [
            ("DER-22", "OWE-08"),
            ("DER-12", "OWE-12"),
            ("DER-23", "OWE-07"),
            ("DER-23", "OWE-13"),
        ]
        for dst_node, owed_provider in bridge_cases:
            with self.subTest(dst=dst_node, provider=owed_provider):
                saved: list[tuple[int, dict]] = []

                def mut(d: dict, dst=dst_node, prov=owed_provider) -> None:
                    idx = [i for i, e in enumerate(d["edges"]) if e["from"] == prov and e["to"] == dst][0]
                    saved.append((idx, d["edges"].pop(idx)))

                def rev(d: dict) -> None:
                    idx, edge = saved.pop()
                    d["edges"].insert(idx, edge)

                self.assert_break_and_recover(
                    mut,
                    rev,
                    rf"Node {dst_node} is missing required 'requires_admission' edge\(s\) from OWED provider\(s\): \['{owed_provider}'\]",
                )

    def test_admission_edge_drop_with_compensating_edge_fails_and_recovers(self) -> None:
        """Removing required admission edge cannot be masked by adding an unrelated edge."""
        saved: list[tuple[int, dict]] = []
        dummy = {"from": "DER-01", "to": "DER-05", "kind": "derives", "note": "Compensating edge."}

        def mut(d: dict) -> None:
            idx = [i for i, e in enumerate(d["edges"]) if e["from"] == "OWE-02" and e["to"] == "DER-01"][0]
            saved.append((idx, d["edges"].pop(idx)))
            d["edges"].append(dummy)

        def rev(d: dict) -> None:
            d["edges"].pop()
            idx, edge = saved.pop()
            d["edges"].insert(idx, edge)

        self.assert_break_and_recover(
            mut,
            rev,
            r"Node DER-01 is missing required 'requires_admission' edge\(s\) from OWED provider\(s\): \['OWE-02'\]",
        )

    def test_spurious_admission_edge_fails_and_recovers(self) -> None:
        """Adding a requires_admission edge not backed by declared admissions fails."""
        edge = {
            "from": "OWE-03",
            "to": "DER-01",
            "kind": "requires_admission",
            "note": "Spurious unpriced debt edge.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Node DER-01 has 'requires_admission' edge\(s\) from \['OWE-03'\] not matching its declared unpriced_inputs_or_admissions",
        )

    def test_unpriced_debt_injection_fails_and_recovers(self) -> None:
        """Declaring an admission ID without adding the corresponding provider edge fails."""
        def mut(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["unpriced_inputs_or_admissions"].append("S2_symmetric_closure")
                    break

        def rev(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["unpriced_inputs_or_admissions"].remove("S2_symmetric_closure")
                    break

        self.assert_break_and_recover(
            mut,
            rev,
            r"Node DER-01 is missing required 'requires_admission' edge\(s\) from OWED provider\(s\): \['OWE-03'\]",
        )

    def test_unresolved_admission_token_fails_and_recovers(self) -> None:
        """Declaring an admission ID absent from admissions_catalog fails."""
        def mut(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["unpriced_inputs_or_admissions"].append("unknown_admission_token")
                    break

        def rev(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["unpriced_inputs_or_admissions"].remove("unknown_admission_token")
                    break

        self.assert_break_and_recover(
            mut,
            rev,
            r"Node DER-01 references unresolved admission identifier 'unknown_admission_token' not in admissions_catalog",
        )

    def test_s0_host_removal_fails_and_recovers(self) -> None:
        """Removing S0_lean_core_host from a DERIVED node fails."""
        def mut(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["unpriced_inputs_or_admissions"] = [a for a in n["unpriced_inputs_or_admissions"] if a != "S0_lean_core_host"]
                    break

        def rev(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["unpriced_inputs_or_admissions"].insert(0, "S0_lean_core_host")
                    break

        self.assert_break_and_recover(
            mut,
            rev,
            r"DERIVED node DER-01 must declare 'S0_lean_core_host'",
        )

    def test_admissions_catalog_provider_bucket_tampering_fails_and_recovers(self) -> None:
        """Mapping an admission in admissions_catalog to a DERIVED node fails."""
        def mut(d: dict) -> None:
            d["admissions_catalog"]["S1_off_diagonal_pair_witness"] = "DER-01"

        def rev(d: dict) -> None:
            d["admissions_catalog"]["S1_off_diagonal_pair_witness"] = "OWE-02"

        self.assert_break_and_recover(
            mut,
            rev,
            r"Admission 'S1_off_diagonal_pair_witness' provider node 'DER-01' must be in bucket OWED or IMAGINED",
        )


class DagParentReferencingMutationTests(DagMutationAndRecoveryBase):
    def test_nonexistent_parent_node_fails_and_recovers(self) -> None:
        """Edge with non-existent source node DER-999 fails."""
        edge = {
            "from": "DER-999",
            "to": "DER-01",
            "kind": "derives",
            "note": "Reference to missing parent node.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"unknown source node 'DER-999'",
        )

    def test_nonexistent_child_node_fails_and_recovers(self) -> None:
        """Edge with non-existent target node OWE-99 fails."""
        edge = {
            "from": "DER-01",
            "to": "OWE-99",
            "kind": "derives",
            "note": "Reference to missing child node.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"unknown target node 'OWE-99'",
        )

    def test_dangling_node_reference_in_edge_note_fails_and_recovers(self) -> None:
        """Dangling node ID in edge note string fails."""
        edge = {
            "from": "DER-01",
            "to": "DER-05",
            "kind": "derives",
            "note": "Dangling reference to OWE-99 in note.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Dangling node reference 'OWE-99' in edge\[DER-01->DER-05\]\.note",
        )

    def test_dangling_node_reference_in_node_title_fails_and_recovers(self) -> None:
        """Dangling node ID in node title fails."""
        def mut(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["title"] += " References DER-999 in title."
                    break

        def rev(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["title"] = n["title"].replace(" References DER-999 in title.", "")
                    break

        self.assert_break_and_recover(
            mut,
            rev,
            r"Dangling node reference 'DER-999' in node\[DER-01\]\.title",
        )

    def test_dangling_node_reference_in_node_statement_fails_and_recovers(self) -> None:
        """Dangling node ID in node statement fails."""
        def mut(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["statement"] += " References IMG-99 in statement."
                    break

        def rev(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "DER-01":
                    n["statement"] = n["statement"].replace(" References IMG-99 in statement.", "")
                    break

        self.assert_break_and_recover(
            mut,
            rev,
            r"Dangling node reference 'IMG-99' in node\[DER-01\]\.statement",
        )


class DagBucketAndStatusMutationTests(DagMutationAndRecoveryBase):
    def test_invalid_node_bucket_label_fails_and_recovers(self) -> None:
        """Invalid bucket string fails closed."""
        saved: list[str] = []

        def mut(d: dict) -> None:
            saved.append(d["nodes"][0]["bucket"])
            d["nodes"][0]["bucket"] = "CONJECTURED"

        def rev(d: dict) -> None:
            d["nodes"][0]["bucket"] = saved.pop()

        self.assert_break_and_recover(
            mut,
            rev,
            r"has invalid bucket 'CONJECTURED'",
        )

    def test_top_level_bucket_count_mismatch_fails_and_recovers(self) -> None:
        """Mismatch in top-level bucket census fails."""
        saved: list[int] = []

        def mut(d: dict) -> None:
            saved.append(d["buckets"]["DERIVED"]["count"])
            d["buckets"]["DERIVED"]["count"] = 999

        def rev(d: dict) -> None:
            d["buckets"]["DERIVED"]["count"] = saved.pop()

        self.assert_break_and_recover(
            mut,
            rev,
            r"Bucket count mismatch for DERIVED: declared=999, actual=376",
        )

    def test_bridge_obligation_status_revocation_fails_and_recovers(self) -> None:
        """Tampering status_detail of OWE-12 from OPEN_PROOF_OBLIGATION fails conditional derivation DER-12."""
        saved: list[str] = []

        def mut(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "OWE-12":
                    saved.append(n["status_detail"])
                    n["status_detail"] = "DISCHARGED_CLOSED"
                    break

        def rev(d: dict) -> None:
            for n in d["nodes"]:
                if n["id"] == "OWE-12":
                    n["status_detail"] = saved.pop()
                    break

        self.assert_break_and_recover(
            mut,
            rev,
            r"DERIVED_CONDITIONALLY node DER-12 must depend on at least one OWED OPEN_PROOF_OBLIGATION bridge node",
        )

    def test_epistemic_ordering_imagined_to_derived_fails_and_recovers(self) -> None:
        """Edge from IMAGINED to DERIVED fails closed."""
        edge = {
            "from": "IMG-01",
            "to": "DER-01",
            "kind": "extends_to",
            "note": "Illegal dependency of derived node on imagined node.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Epistemic ordering violation: DERIVED node DER-01 cannot depend on IMAGINED node IMG-01",
        )

    def test_epistemic_ordering_imagined_to_owed_fails_and_recovers(self) -> None:
        """Edge from IMAGINED to OWED fails closed."""
        edge = {
            "from": "IMG-01",
            "to": "OWE-09",
            "kind": "motivates_bridge",
            "note": "Illegal dependency of owed node on imagined node.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"Epistemic ordering violation: OWED node OWE-09 cannot depend on IMAGINED node IMG-01",
        )

    def test_invalid_edge_kind_fails_and_recovers(self) -> None:
        """Unsupported edge kind string fails closed."""
        edge = {
            "from": "DER-01",
            "to": "DER-05",
            "kind": "implies",
            "note": "Illegal edge kind.",
        }
        self.assert_break_and_recover(
            lambda d: d["edges"].append(edge),
            lambda d: d["edges"].pop(),
            r"has invalid kind 'implies'",
        )


class DagJunctionAndBridgeResilienceTests(DagMutationAndRecoveryBase):
    def test_unearned_promotion_of_open_bridge_obligations_fails_closed(self) -> None:
        """Marking any of the 8 open bridge obligations as DERIVED fails closed (Requirement R4)."""
        open_bridges = ("OWE-05", "OWE-06", "OWE-07", "OWE-08", "OWE-09", "OWE-10", "OWE-12", "OWE-13")
        for ob in open_bridges:
            with self.subTest(bridge=ob):
                saved_bucket = []
                saved_status = []

                def mut(d: dict, target_id=ob) -> None:
                    for n in d["nodes"]:
                        if n["id"] == target_id:
                            saved_bucket.append(n["bucket"])
                            saved_status.append(n.get("status_detail"))
                            n["bucket"] = "DERIVED"
                            n["status_detail"] = "LEAN4_AND_PYTHON_VERIFIED"
                            break

                def rev(d: dict, target_id=ob) -> None:
                    for n in d["nodes"]:
                        if n["id"] == target_id:
                            n["bucket"] = saved_bucket.pop()
                            n["status_detail"] = saved_status.pop()
                            break

                self.assert_break_and_recover(
                    mut,
                    rev,
                    r"Only OWED or IMAGINED nodes may declare defines_admissions",
                )

    def test_unearned_promotion_of_conditional_derivations_fails_closed(self) -> None:
        """Promoting DER-12, DER-22, or DER-23 without their open bridge admission fails closed."""
        conditional_nodes = [
            ("DER-12", "OWE-12", "wdp_ch01_d03_full_represented_world_bridge_admission"),
            ("DER-22", "OWE-08", "ten_stick_carrier_and_period_four_necessity_admission"),
            ("DER-23", "OWE-07", "operational_witness_acquisition_invocation_admission"),
        ]
        for c_node, bridge_prov, bridge_adm in conditional_nodes:
            with self.subTest(node=c_node, bridge=bridge_prov):
                saved_status = []
                saved_edges = []

                def mut(d: dict, cid=c_node, prov=bridge_prov) -> None:
                    for n in d["nodes"]:
                        if n["id"] == cid:
                            saved_status.append(n["status_detail"])
                            n["status_detail"] = "LEAN4_AND_PYTHON_VERIFIED"
                            break
                    # Drop the bridge admission edge
                    edge_idx = [i for i, e in enumerate(d["edges"]) if e["from"] == prov and e["to"] == cid][0]
                    saved_edges.append((edge_idx, d["edges"].pop(edge_idx)))

                def rev(d: dict, cid=c_node) -> None:
                    idx, edge = saved_edges.pop()
                    d["edges"].insert(idx, edge)
                    for n in d["nodes"]:
                        if n["id"] == cid:
                            n["status_detail"] = saved_status.pop()
                            break

                self.assert_break_and_recover(
                    mut,
                    rev,
                    rf"Node {c_node} is missing required 'requires_admission' edge\(s\) from OWED provider\(s\): \['{bridge_prov}'\]",
                )

    def test_preservation_of_all_184_admission_edges_and_zero_drift(self) -> None:
        """All 566 admission edges exist, map to OWED providers, and match declared admissions."""
        summary = validator.validate_dag_data(self.data, root=ROOT)
        self.assertEqual(summary["requires_admission_edges"], 566)

        adm_edges = [e for e in self.data["edges"] if e.get("kind") == "requires_admission"]
        self.assertEqual(len(adm_edges), 566)

        node_by_id = {n["id"]: n for n in self.data["nodes"]}
        for edge in adm_edges:
            src = edge["from"]
            dst = edge["to"]
            self.assertEqual(node_by_id[src]["bucket"], "OWED")
            self.assertIn(node_by_id[dst]["bucket"], {"DERIVED", "OWED"})

    def test_disconnected_bridge_node_deletion_fails_and_recovers(self) -> None:
        """Deleting disconnected open bridge OWE-05 fails closed under bucket count census."""
        saved_node = []
        saved_catalog_entry = []

        def mut(d: dict) -> None:
            idx = [i for i, n in enumerate(d["nodes"]) if n["id"] == "OWE-05"][0]
            saved_node.append((idx, d["nodes"].pop(idx)))
            for adm_id, prov in list(d["admissions_catalog"].items()):
                if prov == "OWE-05":
                    saved_catalog_entry.append((adm_id, d["admissions_catalog"].pop(adm_id)))

        def rev(d: dict) -> None:
            idx, node = saved_node.pop()
            d["nodes"].insert(idx, node)
            for adm_id, prov in saved_catalog_entry:
                d["admissions_catalog"][adm_id] = prov
            saved_catalog_entry.clear()

        self.assert_break_and_recover(
            mut,
            rev,
            r"Bucket count mismatch for OWED: declared=62, actual=61",
        )

    def test_substrate_admission_token_removal_fails_and_recovers(self) -> None:
        """Removing S0_lean_core_host from admissions_catalog fails closed."""
        saved_val = []

        def mut(d: dict) -> None:
            saved_val.append(d["admissions_catalog"].pop("S0_lean_core_host"))

        def rev(d: dict) -> None:
            d["admissions_catalog"]["S0_lean_core_host"] = saved_val.pop()

        self.assert_break_and_recover(
            mut,
            rev,
            r"Node OWE-01 declares defines_admissions entry 'S0_lean_core_host' not mapped to OWE-01 in admissions_catalog",
        )


if __name__ == "__main__":
    unittest.main()
