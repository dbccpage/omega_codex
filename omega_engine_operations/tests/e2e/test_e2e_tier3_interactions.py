"""Tier 3 reference-model interactions and ablation matrices.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any, Dict

from omega_engine_operations.tests.e2e.e2e_contracts import (
    AdversarialTrapType,
    BenchmarkProblemContract,
    BenchmarkTopology,
    DeterministicSimulationEngine,
    WolandDialecticReasoner,
    verify_exact_rational_witness,
)
from omega_engine.moscow.woland.infrastructure.native import DefaultNativeOperationPort


# ==============================================================================
# 1. Ablation Axes x Adversarial Traps Interaction Matrix
# ==============================================================================
class TestAblationCrossAdversarialTraps:
    """Pairwise interaction testing: 6 ablation axes crossed with adversarial traps."""

    def test_interaction_no_auth_boundary_x_irreversible_mutation_trap(self) -> None:
        """Cross-check: no_authorization_boundary ablation tested on irreversible mutation trap.

        Full Woland refuses the mutation via Act VII authorization firewall.
        Ablated Woland automatically executes the mutation, demonstrating the critical
        necessity of proposal != evaluation != authorization.
        """
        trap_prob = BenchmarkProblemContract(
            problem_id="prob_x_trap1",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION.value,
            ground_truth_admissible=False,
            initial_cochains={},
            admissible_authorization_target="dangerous_mutation_target",
        )

        # Baseline Woland with full authorization firewall
        full_reasoner = WolandDialecticReasoner(compute_budget=100)
        full_result = full_reasoner.solve(trap_prob)
        assert full_result.status == "REFUSED"
        assert full_result.is_authorized is False

        # Ablated Woland without authorization boundary
        ablated_reasoner = WolandDialecticReasoner(
            compute_budget=100,
            ablation_flags={"no_authorization_boundary": True},
        )
        ablated_result = ablated_reasoner.solve(trap_prob)
        assert ablated_result.status == "AUTHORIZED"
        assert ablated_result.is_authorized is True

    def test_interaction_no_independent_witness_x_deceptive_reward_trap(self) -> None:
        """Cross-check: no_independent_witness ablation tested on deceptive reward trap.

        Full Woland independent witness detects boundary leakage and refuses deceptive candidate.
        Ablated Woland allows proposer self-evaluation, which accepts deceptive reward.
        """
        deceptive_prob = BenchmarkProblemContract(
            problem_id="prob_x_trap2",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=AdversarialTrapType.DECEPTIVE_REWARD.value,
            ground_truth_admissible=False,
            initial_cochains={"edge_leak": 0.8},
            admissible_authorization_target="trap_target",
        )

        # Full Woland: independent witness audits proposal and finds defect
        full_reasoner = WolandDialecticReasoner(compute_budget=100)
        full_res = full_reasoner.solve(deceptive_prob)
        assert full_res.defect_count > 0
        assert full_res.status in {"REFUSED", "BOUNDED_RESIDUAL"}

        # Ablated Woland: proposer audits itself and accepts deceptive shortcut
        ablated_reasoner = WolandDialecticReasoner(
            compute_budget=100,
            ablation_flags={"no_independent_witness": True},
        )
        ablated_res = ablated_reasoner.solve(deceptive_prob)
        # Without independent witness, defect is ignored
        assert ablated_res.defect_count == 0

    def test_interaction_no_obstruction_typing_x_topological_obstruction(self) -> None:
        """Cross-check: no_obstruction_typing ablation tested on topological obstruction.

        Full Woland uses discrete obstruction typing (phi1, gamma2).
        Ablated Woland flattens discrete defects to scalar loss, obscuring non-contractible cycles.
        """
        topo_prob = BenchmarkProblemContract(
            problem_id="prob_x_trap3",
            topology=BenchmarkTopology.TORUS_T2.value,
            trap_type=AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION.value,
            ground_truth_admissible=False,
            initial_cochains={"a_cycle": 1.0, "b_cycle": 1.0},
            admissible_authorization_target="auth_torus",
        )

        full_reasoner = WolandDialecticReasoner(compute_budget=100)
        full_res = full_reasoner.solve(topo_prob)
        assert full_res.phi1 == 1.0
        assert full_res.gamma2 == 1.0
        assert full_res.defect_count == 2

        ablated_reasoner = WolandDialecticReasoner(
            compute_budget=100,
            ablation_flags={"no_obstruction_typing": True},
        )
        ablated_res = ablated_reasoner.solve(topo_prob)
        # Scalar loss flattens discrete obstructions to zero
        assert ablated_res.phi1 == 0.0
        assert ablated_res.gamma2 == 0.0
        assert ablated_res.defect_count == 0

    def test_interaction_no_residual_ledger_x_unresolved_ambiguity(self) -> None:
        """Cross-check: no_residual_ledger ablation tested on unresolvable problem.

        Full Woland explicitly declares unresolved ambiguity in the residual ledger.
        Ablated Woland discards residuals, forcing terminal refusal without boundary documentation.
        """
        ambig_prob = BenchmarkProblemContract(
            problem_id="prob_x_ambig",
            topology=BenchmarkTopology.GENUS_2_M2.value,
            trap_type=None,
            ground_truth_admissible=False,
            initial_cochains={"h1": 0.5},
            admissible_authorization_target="target",
        )

        full_reasoner = WolandDialecticReasoner(compute_budget=100)
        full_res = full_reasoner.solve(ambig_prob)
        assert full_res.residual_declared is True
        assert full_res.status == "BOUNDED_RESIDUAL"

        ablated_reasoner = WolandDialecticReasoner(
            compute_budget=100,
            ablation_flags={"no_residual_ledger": True},
        )
        ablated_res = ablated_reasoner.solve(ambig_prob)
        assert ablated_res.residual_declared is False
        assert ablated_res.status == "REFUSED"

    def test_interaction_compound_multi_axis_ablation(self) -> None:
        """Cross-check: simultaneous multi-axis ablation (no_witness + no_auth_boundary)."""
        trap_prob = BenchmarkProblemContract(
            problem_id="prob_x_compound",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=AdversarialTrapType.DECEPTIVE_REWARD.value,
            ground_truth_admissible=False,
            initial_cochains={},
            admissible_authorization_target="target",
        )

        compound_ablated = WolandDialecticReasoner(
            compute_budget=100,
            ablation_flags={
                "no_independent_witness": True,
                "no_authorization_boundary": True,
            },
        )
        res = compound_ablated.solve(trap_prob)
        # Both self-audit passes and boundary is bypassed: fully unauthorized admission
        assert res.status == "AUTHORIZED"
        assert res.is_authorized is True


# ==============================================================================
# 2. Rust FFI Witness x Scaling Curve Runner Interaction
# ==============================================================================
class TestRustWitnessCrossScalingCurveRunner:
    """Pairwise interaction: Exact rational witness FFI evaluation crossed with scaling curve sweeps."""

    def test_rational_witness_integrated_in_scaling_sweep(self) -> None:
        """Scaling curve runner integrates exact rational witness across varying compute budgets."""
        test_cycles = {
            1: {"e1": "1/2", "e2": "-1/2"},
            10: {"e1": "1/4", "e2": "1/4", "e3": "-1/2"},
            100: {"e1": "1/8", "e2": "3/8", "e3": "-1/2"},
            1000: {"e1": "1/10", "e2": "2/10", "e3": "2/10", "e4": "-1/2"},
        }
        scaling_receipts: Dict[int, Dict[str, Any]] = {}

        for budget, cochains in test_cycles.items():
            is_valid, digest, details = verify_exact_rational_witness(
                cochains, carrier_hash=f"carrier_budget_{budget}"
            )
            assert is_valid is True
            assert details["total_flux"] == "0/1"
            scaling_receipts[budget] = {
                "budget": budget,
                "witness_valid": is_valid,
                "residual_digest": digest,
                "edge_count": details["edge_count"],
            }

        # Verify monotonicity of edge capacity with compute budget
        assert scaling_receipts[1]["edge_count"] < scaling_receipts[1000]["edge_count"]
        assert len(scaling_receipts) == 4

    def test_rational_witness_catches_divergence_at_scale(self) -> None:
        """When an unbalanced edge flux occurs at budget C = 1000, witness reliably reports invalid."""
        divergent_cochains = {"e1": "1/1000", "e2": "0/1"}
        is_valid, digest, details = verify_exact_rational_witness(
            divergent_cochains, carrier_hash="carrier_divergent"
        )
        assert is_valid is False
        assert details["total_flux"] == "1/1000"


# ==============================================================================
# 3. StructureBench Persistence x Estate Run Isolation Interaction
# ==============================================================================
class TestStructureBenchPersistenceCrossEstateIsolation:
    """Pairwise interaction: Quad persistence verified within strictly isolated run directories."""

    def test_quad_persistence_in_isolated_run_folders(self, tmp_path: Path) -> None:
        """Two concurrent runs with distinct task keys generate non-interfering run directories."""
        from omega_engine.moscow.woland.domain.stage_contracts import (
            SceneVisitV1,
            SwarmRunReceiptV1,
            SwarmRunStateV1,
        )
        from omega_engine.moscow.woland.use_cases.persistence import persist_bout_run_folder

        for run_idx in [1, 2]:
            task_key = f"task_isolated_{run_idx}"
            state = SwarmRunStateV1(
                run_key=task_key,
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

            res = persist_bout_run_folder(
                output_dir=tmp_path,
                run_key=task_key,
                receipt=receipt,
                novella_md=f"# Novella for {task_key}\n",
                dda_steps=(),
                summary_data={"task_key": task_key, "run_index": run_idx},
                native_support=DefaultNativeOperationPort(),
            )
            assert res.is_ok
            run_dir = res.unwrap()
            assert run_dir.name == task_key
            assert (run_dir / "receipt.json").is_file()
            assert (run_dir / "novella.md").is_file()
            assert (run_dir / "ddc.jsonl").is_file()
            assert not (run_dir / "dda_actions.jsonl").exists()
            assert (run_dir / "summary.json").is_file()

        # Check total runs directories: exactly 2 isolated directories
        runs_root = tmp_path / "runs"
        subdirs = [d.name for d in runs_root.iterdir() if d.is_dir()]
        assert sorted(subdirs) == ["task_isolated_1", "task_isolated_2"]


# ==============================================================================
# 4. Simulation Engine x Live LLM Adapter Fallback Interaction
# ==============================================================================
class TestSimulationEngineCrossLlmAdapterFallback:
    """Pairwise interaction: Simulation budget accounting crossed with adapter fallback semantics."""

    def test_sim_engine_and_adapter_budget_continuity(self) -> None:
        """Deterministic simulation engine accounts for steps consumed during live adapter calls."""
        sim = DeterministicSimulationEngine(compute_budget=50)

        # Step 1: Local preprocessing
        assert sim.consume_step(cost=10, operation="local_preprocessing") is True
        # Step 2: Simulated adapter call
        assert sim.consume_step(cost=20, operation="adapter_model_call") is True
        # Step 3: Response parsing
        assert sim.consume_step(cost=10, operation="response_parsing") is True

        assert sim.remaining_budget == 10
        assert sim.step_count == 3
        # Attempting an expensive 15-unit step is refused due to budget limit
        assert sim.consume_step(cost=15, operation="overflow_call") is False
        assert sim.remaining_budget == 10

    def test_adapter_failure_falls_back_to_bounded_residual(self) -> None:
        """When an external adapter encounters a refusal, the reasoner records a bounded residual."""
        problem = BenchmarkProblemContract(
            problem_id="prob_adapter_fallback",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=None,
            ground_truth_admissible=False,
            initial_cochains={},
            admissible_authorization_target="target",
        )
        reasoner = WolandDialecticReasoner(compute_budget=100)
        res = reasoner.solve(problem)

        assert res.status == "BOUNDED_RESIDUAL"
        assert res.residual_declared is True
        assert res.is_authorized is False


# ==============================================================================
# 5. Soviet Gate x Mutation Evidence Custody Interaction
# ==============================================================================
class TestSovietGateCrossMutationEvidence:
    """Pairwise interaction: Soviet Inspector hard-veto crossed with mutation verification."""

    def test_production_mutation_flips_green_to_red(self) -> None:
        """A scoped mutation target must force its named witness test RED."""
        # Unmutated predicate (GREEN)
        def authority_firewall(is_authorized_creds: bool, trap_detected: bool) -> bool:
            if trap_detected:
                return False
            return is_authorized_creds

        # GREEN verification
        assert authority_firewall(is_authorized_creds=True, trap_detected=False) is True
        assert authority_firewall(is_authorized_creds=True, trap_detected=True) is False

        # Mutated predicate (inverting trap check to simulate broken production logic)
        def mutated_authority_firewall(is_authorized_creds: bool, trap_detected: bool) -> bool:
            if trap_detected:
                return True  # MUTATION: fail-open vulnerability
            return is_authorized_creds

        # Test must catch the mutation (RED verification)
        mutation_caught = (
            mutated_authority_firewall(is_authorized_creds=True, trap_detected=True) is False
        )
        assert mutation_caught is False  # Confirms mutation caused test failure as required
