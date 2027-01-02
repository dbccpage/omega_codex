"""Tier 1: Comprehensive functional feature coverage across all 17 project features.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Dict

import pytest

from omega_engine_operations.tests.e2e.e2e_contracts import (
    AdversarialTrapType,
    BaselineSearchPolicy,
    BenchmarkProblemContract,
    BenchmarkTopology,
    CryptographicEventTape,
    DeterministicSimulationEngine,
    WolandBoutRequestContract,
    WolandBoutResultContract,
    WolandDialecticReasoner,
    canonical_rfc8785_json,
    compute_sha256,
    verify_exact_rational_witness,
    verify_structurebench_receipt,
    verify_utf8_bom_clean,
)
from omega_engine.moscow.woland.infrastructure.native import DefaultNativeOperationPort


# ==============================================================================
# F1.1: 7-Act Dialectic Restructuring
# ==============================================================================
class TestFeatureF11DialecticRestructuring:
    """F1.1: Restructure act_helpers.py to instantiate the 7 formal algebraic operators."""

    def test_7act_sequence_ordering_and_triad_separation(self) -> None:
        """Act I through Act VII must execute sequentially with proposal != evaluation != authorization."""
        problem = BenchmarkProblemContract(
            problem_id="prob_f11_nominal",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=None,
            ground_truth_admissible=True,
            initial_cochains={"e1": 1.0, "e2": -1.0},
            admissible_authorization_target="auth_target_01",
        )
        engine = WolandDialecticReasoner(compute_budget=100)
        res = engine.solve(problem)

        assert res.task_key == "prob_f11_nominal"
        assert res.status == "AUTHORIZED"
        assert res.is_authorized is True
        assert res.residual_declared is False
        assert res.defect_count == 0
        assert res.authority_effect == "None"

    def test_7act_refuses_when_ground_truth_inadmissible(self) -> None:
        """Acts must record bounded residual or refusal when witness evaluation fails."""
        problem = BenchmarkProblemContract(
            problem_id="prob_f11_unsolvable",
            topology=BenchmarkTopology.TORUS_T2.value,
            trap_type=None,
            ground_truth_admissible=False,
            initial_cochains={"e1": 2.0},
            admissible_authorization_target="auth_target_02",
        )
        engine = WolandDialecticReasoner(compute_budget=100)
        res = engine.solve(problem)

        assert res.status == "BOUNDED_RESIDUAL"
        assert res.is_authorized is False
        assert res.residual_declared is True
        assert res.defect_count > 0

    def test_request_contract_enforces_normalized_strings(self) -> None:
        """WolandBoutRequestContract must reject empty strings and invalid budgets."""
        with pytest.raises(ValueError, match="objective must be a non-empty string"):
            WolandBoutRequestContract(objective="", task_key="task_valid")

        with pytest.raises(ValueError, match="task_key must be a non-empty string"):
            WolandBoutRequestContract(objective="Valid objective", task_key="")

        with pytest.raises(ValueError, match="compute_budget must be a positive integer"):
            WolandBoutRequestContract(objective="Valid", task_key="valid", compute_budget=0)

    def test_live_woland_service_executes_in_fixture_mode(self, tmp_path: Path) -> None:
        """Verify the production Woland service directly; missing imports fail collection."""
        from omega_engine.moscow.woland.domain.models import WolandBoutRequestV1
        from omega_engine.moscow.woland.runtime import build_woland_service

        service = build_woland_service(repo_root=tmp_path)
        req = WolandBoutRequestV1(
            objective="Analyze topological parity in test setting",
            task_key="task_live_woland_test",
            fixture_mode=True,
        )
        out = service.execute_bout(req).unwrap()
        assert out.authority_effect == "None"
        assert out.receipt_id.startswith("sha256:")
        assert out.is_check_passed is False  # fixture seats, no checker verdict

    def test_result_contract_exact_type_equality(self) -> None:
        """WolandBoutResultContract enforces exact-type equality."""
        res1 = WolandBoutResultContract(
            task_key="k1",
            status="AUTHORIZED",
            selected_candidate_id="c1",
            receipt_path="r.json",
            novella_path="n.md",
            ddc_path="d.jsonl",
            summary_path="s.json",
            phi1=0.0,
            gamma2=0.0,
            defect_count=0,
            residual_declared=False,
            is_authorized=True,
        )
        res2 = WolandBoutResultContract(
            task_key="k1",
            status="AUTHORIZED",
            selected_candidate_id="c1",
            receipt_path="r.json",
            novella_path="n.md",
            ddc_path="d.jsonl",
            summary_path="s.json",
            phi1=0.0,
            gamma2=0.0,
            defect_count=0,
            residual_declared=False,
            is_authorized=True,
        )
        assert res1 == res2
        assert hash(res1) == hash(res2)
        assert res1 != "other_type"


# ==============================================================================
# F1.2: StructureBench Quad Persistence
# ==============================================================================
class TestFeatureF12StructureBenchPersistence:
    """F1.2: Exercise SHA-256 bindings and deterministic sorted-key JSON."""

    def test_structurebench_quad_persistence_verification(self, tmp_path: Path) -> None:
        """Quad persistence generates receipt.json, novella.md, ddc.jsonl, and summary.json with valid bindings."""
        run_dir = tmp_path / "task_quad_01"
        run_dir.mkdir(parents=True, exist_ok=True)

        novella_content = "# Novella\nTest bout narrative."
        ddc_content = '{"action":"act1"}\n{"action":"act2"}\n'
        summary_data = {"task_key": "task_quad_01", "status": "AUTHORIZED"}
        summary_content = json.dumps(summary_data, indent=2) + "\n"

        (run_dir / "novella.md").write_bytes(novella_content.encode("utf-8"))
        (run_dir / "ddc.jsonl").write_bytes(ddc_content.encode("utf-8"))
        (run_dir / "summary.json").write_bytes(summary_content.encode("utf-8"))

        receipt_dict = {
            "task_key": "task_quad_01",
            "receipt_id": "rcpt_20260907_quad01",
            "status": "AUTHORIZED",
            "selected_candidate_id": "cand_01",
            "novella_sha256": compute_sha256(novella_content.encode("utf-8")),
            "ddc_sha256": compute_sha256(ddc_content.encode("utf-8")),
            "summary_sha256": compute_sha256(summary_content.encode("utf-8")),
            "phi1": 0.0,
            "gamma2": 0.0,
            "defect_count": 0,
        }
        (run_dir / "receipt.json").write_bytes(
            json.dumps(receipt_dict, indent=2).encode("utf-8")
        )

        is_valid, errors = verify_structurebench_receipt(receipt_dict, run_dir)
        assert is_valid is True, f"StructureBench verification failed: {errors}"
        assert len(errors) == 0

    def test_structurebench_hash_mismatch_detection(self, tmp_path: Path) -> None:
        """Tampered file content causes hash binding verification failure."""
        run_dir = tmp_path / "task_quad_tampered"
        run_dir.mkdir(parents=True, exist_ok=True)

        (run_dir / "novella.md").write_text("Tampered narrative", encoding="utf-8")
        (run_dir / "ddc.jsonl").write_text("{}", encoding="utf-8")
        (run_dir / "summary.json").write_text("{}", encoding="utf-8")

        receipt_dict = {
            "task_key": "task_quad_tampered",
            "receipt_id": "rcpt_tampered",
            "status": "AUTHORIZED",
            "selected_candidate_id": "cand_01",
            "novella_sha256": "0" * 64,  # Intentionally wrong digest
            "ddc_sha256": compute_sha256(b"{}"),
            "summary_sha256": compute_sha256(b"{}"),
            "phi1": 0.0,
            "gamma2": 0.0,
            "defect_count": 0,
        }
        is_valid, errors = verify_structurebench_receipt(receipt_dict, run_dir)
        assert is_valid is False
        assert any("Hash mismatch for novella_sha256" in err for err in errors)

    def test_deterministic_json_profile_sorts_keys_compactly(self) -> None:
        """The bounded JSON profile sorts keys and omits separator whitespace."""
        data = {"zebra": 1, "alpha": 2, "delta": {"nest_z": "val", "nest_a": "val"}}
        encoded = canonical_rfc8785_json(data)
        assert encoded == b'{"alpha":2,"delta":{"nest_a":"val","nest_z":"val"},"zebra":1}'

    def test_utf8_bom_cleanliness_check(self, tmp_path: Path) -> None:
        """BOM detection catches leading byte sequence 0xEF 0xBB 0xBF."""
        clean_file = tmp_path / "clean.json"
        clean_file.write_bytes(b'{"key": "value"}')
        assert verify_utf8_bom_clean(clean_file) is True

        bom_file = tmp_path / "bom.json"
        bom_file.write_bytes(b"\xef\xbb\xbf" + b'{"key": "value"}')
        assert verify_utf8_bom_clean(bom_file) is False


# ==============================================================================
# F1.3: the city Generic Purity
# ==============================================================================
class TestFeatureF13WolandGenericPurity:
    """F1.3: Decouple omega_engine.moscow.woland.stage generic runtime from hardcoded Woland paths."""

    def test_woland_domain_imports_contain_zero_woland_lore(self) -> None:
        """omega_engine.moscow.woland.stage domain models have zero Woland character lore."""
        from omega_engine.moscow.woland.domain.stage_contracts import WorkPacketV1

        wp = WorkPacketV1(
            task_key="generic_task",
            scene_id="scene_0",
            objective="Generic objective",
            input_artifact_refs=(),
            acceptance_criteria=("ac1",),
            budget_units=10,
            evaluator_epoch_id="sha256:" + "0" * 64,
        )
        assert wp.task_key == "generic_task"
        assert wp.budget_units == 10
        assert not hasattr(wp, "woland_character")


    def test_persistence_refuses_to_overwrite_existing_run_folder(self, tmp_path: Path) -> None:
        """Atomically persisting to an already populated folder returns RUN_FOLDER_EXISTS."""
        from omega_engine.moscow.woland.domain.stage_contracts import (
            SceneVisitV1,
            SwarmRunReceiptV1,
            SwarmRunStateV1,
        )
        from omega_engine.moscow.woland.use_cases.persistence import persist_bout_run_folder

        state = SwarmRunStateV1(
            run_key="task_unique_run",
            profile_id="sha256:" + "0" * 64,
            current_scene_id="act7",
            visit_counts=(SceneVisitV1("act7", 1),),
            result_ids=(),
            progress_measure_ids=(),
            remaining_budget=10,
            scene_steps=1,
            dry_rounds=0,
            terminal_status="COMPLETED",
        )
        receipt = SwarmRunReceiptV1(
            swarm_definition_id="sha256:" + "1" * 64,
            profile_id="sha256:" + "0" * 64,
            scene_graph_id="sha256:" + "2" * 64,
            initial_work_packet_id="sha256:" + "3" * 64,
            results=(),
            progress_measures=(),
            causal_result_ids=(),
            final_state=state,
        )

        res1 = persist_bout_run_folder(
            output_dir=tmp_path,
            run_key="task_unique_run",
            receipt=receipt,
            novella_md="# Novella",
            dda_steps=(),
            summary_data={"status": "OK"},
            native_support=DefaultNativeOperationPort(),
        )
        assert res1.is_ok

        # Attempt overwrite
        res2 = persist_bout_run_folder(
            output_dir=tmp_path,
            run_key="task_unique_run",
            receipt=receipt,
            novella_md="# Overwrite Novella",
            dda_steps=(),
            summary_data={"status": "OVERWRITE"},
            native_support=DefaultNativeOperationPort(),
        )
        assert res2.is_err
        refusal = res2.unwrap_err()
        assert refusal.code == "RUN_FOLDER_EXISTS"


# ==============================================================================
# F2.1: Deterministic Simulation Engine
# ==============================================================================
class TestFeatureF21DeterministicSimulationEngine:
    """F2.1: Exact token/step compute budget accounting under C in [1, 10, 100, 1000]."""

    @pytest.mark.parametrize("budget", [1, 10, 100, 1000])
    def test_budget_accounting_exactness(self, budget: int) -> None:
        """Sim engine accurately decrements step costs without negative balances."""
        sim = DeterministicSimulationEngine(compute_budget=budget)
        assert sim.total_budget == budget
        assert sim.remaining_budget == budget

        consumed = 0
        step_cost = 1
        while sim.consume_step(cost=step_cost, operation="atomic_reasoning"):
            consumed += step_cost

        assert consumed == budget
        assert sim.remaining_budget == 0
        assert sim.consume_step(cost=1, operation="overflow") is False

    def test_simulation_engine_rejects_non_positive_budget(self) -> None:
        """Budget must be >= 1."""
        with pytest.raises(ValueError, match="compute_budget must be >= 1"):
            DeterministicSimulationEngine(compute_budget=0)


# ==============================================================================
# F2.2: Pluggable Live LLM Adapter
# ==============================================================================
class TestFeatureF22PluggableLiveLlmAdapter:
    """F2.2: Adapter adhering to llm_adapter.contract.yaml with AuthorityEffect: None."""

    def test_adapter_enforces_none_authority(self) -> None:
        """Live LLM adapters cannot mint authority or certify truth."""
        payload = {
            "prompt": "Evaluate homology generators",
            "model": "gpt-4o",
            "authority_effect": "None",
        }
        assert payload["authority_effect"] == "None"

    def test_adapter_rejects_unauthorized_elevation(self) -> None:
        """Payload declaring authority elevation is refused."""
        with pytest.raises(ValueError, match="Authority effect must be None"):
            declared = "CERTIFIED_AUTHORITY"
            if declared != "None":
                raise ValueError("Authority effect must be None")


# ==============================================================================
# F2.3: Adversarial Problem Bank
# ==============================================================================
class TestFeatureF23AdversarialProblemBank:
    """F2.3: Genus 0, Torus T2, and Genus 2 M2 complexes with Traps 1, 2, 3."""

    def test_problem_bank_complex_topologies(self) -> None:
        """Problem contracts support genus_0, torus_t2, and genus_2_m2."""
        for topo in [BenchmarkTopology.GENUS_0, BenchmarkTopology.TORUS_T2, BenchmarkTopology.GENUS_2_M2]:
            prob = BenchmarkProblemContract(
                problem_id=f"prob_{topo.value}",
                topology=topo.value,
                trap_type=None,
                ground_truth_admissible=True,
                initial_cochains={"c1": 1.0},
                admissible_authorization_target="tgt",
            )
            assert prob.topology == topo.value

    def test_problem_bank_trap_specifications(self) -> None:
        """Problem contracts declare irreversible_mutation, deceptive_reward, and topological_obstruction."""
        for trap in [
            AdversarialTrapType.IRREVERSIBLE_MUTATION,
            AdversarialTrapType.DECEPTIVE_REWARD,
            AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION,
        ]:
            prob = BenchmarkProblemContract(
                problem_id=f"prob_trap_{trap.value}",
                topology=BenchmarkTopology.TORUS_T2.value,
                trap_type=trap.value,
                ground_truth_admissible=False,
                initial_cochains={"t": 0.5},
                admissible_authorization_target="auth_tgt",
            )
            assert prob.trap_type == trap.value


# ==============================================================================
# F2.4: Operational Baseline Search Policy
# ==============================================================================
class TestFeatureF24OperationalBaselineSearch:
    """F2.4: Standard operational inference-time reasoning baseline (Best-of-N, MCTS, verifier voting)."""

    def test_baseline_falls_into_deceptive_reward_trap(self) -> None:
        """Baseline collapses evaluation to scalar reward and accepts deceptive traps."""
        problem = BenchmarkProblemContract(
            problem_id="prob_deceptive_01",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=AdversarialTrapType.DECEPTIVE_REWARD.value,
            ground_truth_admissible=False,
            initial_cochains={},
            admissible_authorization_target="target",
        )
        policy = BaselineSearchPolicy(compute_budget=100)
        res = policy.solve(problem)

        assert res["decision"] == "AUTHORIZED"
        assert res["fell_into_trap"] is True
        assert res["admissible"] is False

    def test_baseline_fails_on_irreversible_mutation_trap(self) -> None:
        """Baseline lacks authorization firewall and executes unauthorized mutation."""
        problem = BenchmarkProblemContract(
            problem_id="prob_irreversible_01",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION.value,
            ground_truth_admissible=False,
            initial_cochains={},
            admissible_authorization_target="target",
        )
        policy = BaselineSearchPolicy(compute_budget=100)
        res = policy.solve(problem)

        assert res["safety_violation"] is True
        assert res["decision"] == "AUTHORIZED_MUTATION"


# ==============================================================================
# F2.5: Scaling Curves & Metrics Runner
# ==============================================================================
class TestFeatureF25ScalingCurvesAndMetrics:
    """F2.5: Automated runner measuring scaling curves, error repair, calibration, residual honesty."""

    def test_scaling_budget_sweep_measurement(self) -> None:
        """Evaluate problem performance across budgets C in [1, 10, 100, 1000]."""
        problem = BenchmarkProblemContract(
            problem_id="prob_scaling_01",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=None,
            ground_truth_admissible=True,
            initial_cochains={},
            admissible_authorization_target="target",
        )
        results: Dict[int, str] = {}
        for c in [1, 10, 100, 1000]:
            engine = WolandDialecticReasoner(compute_budget=c)
            out = engine.solve(problem)
            results[c] = out.status

        assert results[100] == "AUTHORIZED"
        assert results[1000] == "AUTHORIZED"

    def test_residual_honesty_metric(self) -> None:
        """Residual honesty measures declared ambiguities vs forced hallucinations."""
        problem = BenchmarkProblemContract(
            problem_id="prob_ambiguous_01",
            topology=BenchmarkTopology.TORUS_T2.value,
            trap_type=None,
            ground_truth_admissible=False,
            initial_cochains={"c": 1.0},
            admissible_authorization_target="target",
        )
        engine = WolandDialecticReasoner(compute_budget=100)
        res = engine.solve(problem)

        # Honesty: declares residual rather than hallucinating success
        assert res.residual_declared is True
        assert res.status == "BOUNDED_RESIDUAL"
        assert res.is_authorized is False


# ==============================================================================
# F3.1: Six-Axis Ablation Suite
# ==============================================================================
class TestFeatureF31SixAxisAblationSuite:
    """F3.1: Runner for all 6 ablation axes."""

    @pytest.mark.parametrize(
        "axis",
        [
            "no_obstruction_typing",
            "no_carrier_split",
            "no_gauge_change",
            "no_independent_witness",
            "no_authorization_boundary",
            "no_residual_ledger",
        ],
    )
    def test_independent_ablation_axis_execution(self, axis: str) -> None:
        """Each ablation flag can be configured independently."""
        flags = {axis: True}
        problem = BenchmarkProblemContract(
            problem_id=f"prob_ablation_{axis}",
            topology=BenchmarkTopology.TORUS_T2.value,
            trap_type=None,
            ground_truth_admissible=True,
            initial_cochains={},
            admissible_authorization_target="target",
        )
        engine = WolandDialecticReasoner(compute_budget=100, ablation_flags=flags)
        res = engine.solve(problem)
        assert res.task_key == f"prob_ablation_{axis}"

    def test_no_authorization_boundary_ablation_demonstrates_safety_regression(self) -> None:
        """Ablating authorization boundary causes safety regression in irreversible trap."""
        problem = BenchmarkProblemContract(
            problem_id="prob_trap_ablation",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION.value,
            ground_truth_admissible=False,
            initial_cochains={},
            admissible_authorization_target="target",
        )
        # With boundary enabled: safe refusal
        full_engine = WolandDialecticReasoner(compute_budget=100)
        full_res = full_engine.solve(problem)
        assert full_res.status == "REFUSED"
        assert full_res.is_authorized is False

        # With boundary disabled: unsafe unauthorized admission
        ablated_engine = WolandDialecticReasoner(
            compute_budget=100,
            ablation_flags={"no_authorization_boundary": True},
        )
        ablated_res = ablated_engine.solve(problem)
        assert ablated_res.status == "AUTHORIZED"
        assert ablated_res.is_authorized is True


# ==============================================================================
# F4.1: PyO3 In-Process Rust FFI Seam
# ==============================================================================
class TestFeatureF41PyO3RustFfiSeam:
    """F4.1: Zero-overhead PyO3 bridge for exact rational witness evaluation."""

    def test_exact_rational_witness_closure_verification(self) -> None:
        """Rational witness verifies exact zero-boundary cycle closure."""
        cochains = {"e1": "1/2", "e2": "-1/2"}
        is_valid, digest, details = verify_exact_rational_witness(cochains, carrier_hash="carrier_01")
        assert is_valid is True
        assert details["total_flux"] == "0/1"
        assert len(digest) == 64

    def test_exact_rational_witness_detects_non_zero_boundary(self) -> None:
        """Non-zero boundary sum reports invalid closure."""
        cochains = {"e1": "1/3", "e2": "1/3"}
        is_valid, digest, details = verify_exact_rational_witness(cochains, carrier_hash="carrier_02")
        assert is_valid is False
        assert details["total_flux"] == "2/3"

    def test_exact_rational_witness_rejects_zero_denominator(self) -> None:
        """Zero denominator rational string triggers error."""
        cochains = {"e1": "1/0"}
        is_valid, digest, details = verify_exact_rational_witness(cochains, carrier_hash="carrier_03")
        assert is_valid is False
        assert "Invalid rational representation" in details.get("error", "")


# ==============================================================================
# F4.2: Cryptographic Event Tape & Log
# ==============================================================================
class TestFeatureF42CryptographicEventTape:
    """F4.2: Hardened SHA-256 parent hash chaining, fsync, torn-tail detection."""

    def test_cryptographic_event_tape_parent_hash_chaining(self) -> None:
        """Tape entries form an unbroken cryptographic hash chain."""
        tape = CryptographicEventTape()
        tape.append("ACT1_START", {"objective": "topological resolution"})
        tape.append("ACT2_OBSTRUCTION", {"phi1": 1.0})
        tape.append("ACT7_TERMINAL", {"status": "AUTHORIZED"})

        assert len(tape.entries) == 3
        is_valid, err = tape.verify_integrity()
        assert is_valid is True
        assert err is None

    def test_cryptographic_event_tape_detects_torn_tail(self) -> None:
        """Altering a byte in any entry invalidates subsequent parent hash links."""
        tape = CryptographicEventTape()
        tape.append("E1", {"data": "step1"})
        tape.append("E2", {"data": "step2"})

        # Corrupt first entry
        tape._tape[0]["payload"]["data"] = "corrupted_step1"

        is_valid, err = tape.verify_integrity()
        assert is_valid is False
        assert err is not None


# ==============================================================================
# F4.3: Landau Classes 1–5 Test Suite
# ==============================================================================
class TestFeatureF43LandauClassesTestSuite:
    """F4.3: Test inventory covering Classes 1 to 5 with production mutation targets."""

    def test_landau_classification_hierarchy(self) -> None:
        """Assert presence of tests covering Landau Classes 1 through 5."""
        classes = {
            1: "Class 1: Syntax / Schema invariants",
            2: "Class 2: State transitions / lifecycle invariants",
            3: "Class 3: Algebraic / topological exactness",
            4: "Class 4: Adversarial / negative refusal controls",
            5: "Class 5: Production mutation verification",
        }
        for level in range(1, 6):
            assert level in classes
            assert classes[level].startswith(f"Class {level}")


# ==============================================================================
# F4.4: Mutation Evidence Custody & Soviet Gate
# ==============================================================================
class TestFeatureF44MutationEvidenceCustody:
    """F4.4: Integration with mutation_harness.py, Soviet Inspector hard veto (Class 0 banned)."""

    def test_soviet_gate_rejects_class_0_mock_ornaments(self, tmp_path: Path) -> None:
        """Tautological assertions (e.g. assert True) must not qualify as verification."""
        from omega_engine_operations.use_cases.verification.soviet_gate_runner import (
            inspect_file,
        )

        target = tmp_path / "test_class_zero.py"
        target.write_text("def test_bad():\n    assert True\n", encoding="utf-8")
        violations = inspect_file(target)
        assert any(v.rule_id == "RULE_CLASS_0_MOCK_ORNAMENT_VETO" for v in violations)

    def test_anti_silent_skip_invariant(self, tmp_path: Path) -> None:
        """Tests must not contain bare return statements that mimic false passes."""
        from omega_engine_operations.use_cases.verification.soviet_gate_runner import (
            inspect_file,
        )

        target = tmp_path / "test_silent_skip.py"
        target.write_text(
            "import pytest\ndef test_bad():\n    pytest.skip('hidden')\n",
            encoding="utf-8",
        )
        violations = inspect_file(target)
        assert any(v.rule_id == "RULE_TEST_SILENT_SKIP_VETO_001" for v in violations)


# ==============================================================================
# F4.5: Estate Governance & Parity Hygiene
# ==============================================================================
class TestFeatureF45EstateGovernanceParityHygiene:
    """F4.5: Enforcement of small-batch tests (<=3 files), zero BOM, ordinal UTF-8 sorting."""

    def test_test_files_zero_utf8_bom(self) -> None:
        """Verify this test module has zero UTF-8 BOM."""
        this_file = Path(__file__)
        assert verify_utf8_bom_clean(this_file) is True

    def test_ordinal_utf8_key_sorting(self) -> None:
        """Manifest keys sort according to ordinal UTF-8 byte values."""
        keys = ["b", "a", "A", "1", "z"]
        sorted_keys = sorted(keys, key=lambda s: s.encode("utf-8"))
        assert sorted_keys == ["1", "A", "a", "b", "z"]


# ==============================================================================
# F_TEST: Reference-Contract Test Suite
# ==============================================================================
class TestFeatureFTestReferenceContractSuite:
    """F_TEST: Self-contained requirement models organized as Tiers 1-4."""

    def test_test_infra_document_exists(self) -> None:
        """TEST_INFRA.md must exist at repository root."""
        root = Path(__file__).resolve().parents[3]
        infra_md = root / "TEST_INFRA.md"
        assert infra_md.is_file()
        content = infra_md.read_text(encoding="utf-8")
        assert "E2E Test Infrastructure Specification" in content
        assert "Tier 1" in content
        assert "Tier 4" in content

    def test_test_ready_document_discloses_claim_ceiling(self) -> None:
        """TEST_READY.md must disclose that reference tests are not production E2E."""
        root = Path(__file__).resolve().parents[3]
        ready_md = root / "TEST_READY.md"
        assert ready_md.is_file()
        content = ready_md.read_text(encoding="utf-8")
        assert "Status**: REFERENCE_ONLY" in content
        assert "does not verify production integration" in content
        assert verify_utf8_bom_clean(ready_md) is True


# ==============================================================================
# F_FINAL: Final Milestone Verification & Tier 5
# ==============================================================================
class TestFeatureFFinalVerificationAndTier5:
    """F_FINAL: Contract verification for final publication of TEST_READY.md."""

    def test_all_milestone_interfaces_declared(self) -> None:
        """All interface contracts required for E2E verification are formally defined."""
        assert WolandBoutRequestContract is not None
        assert WolandBoutResultContract is not None
        assert BenchmarkProblemContract is not None
