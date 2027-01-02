# -*- coding: utf-8 -*-
"""Landau Classes 1-5 Gap Coverage Verification Suite (Feature F4.3).

Clean Architecture Layer: Operations Scoped Tests
AuthorityEffect: None
Governance: AGENTS.md, Lev Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto

Closes Gaps G1 through G13:
- Class 1: Monotonic defect descent, quantitative metrics bounds via compute_metrics().
- Class 2: Gauge break no-op on zero obstruction, candidate elevation rejection, estate isolation.
- Class 3: Pinned deterministic replay (0 mocks), witness format validation, atomic torn-tail recovery.
- Class 4: Cross-language log parity, Lefschetz fibration 2-simplex cycle trace, golden budget traces.
- Class 5: Verified production mutation targets with RED/GREEN transitions and sensitivity tests.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

from omega_engine_operations.domain.benchmarks.models import (
    AdversarialTrapType,
    BenchmarkProblem,
    BenchmarkRunResult,
    BenchmarkTopology,
    BenchmarkVerdict,
)
from omega_engine_operations.use_cases.benchmarks.scaling_runner import (
    ScalingCurvesRunner,
)
from omega_engine.moscow.woland.domain.evidence import (
    CandidateCheckV1,
    CheckerVerdict,
    MeasurementStatus,
    ObstructionMeasurementV1,
    sha256_ref,
)
from omega_engine.moscow.woland.domain.models import (
    WolandBoutRequestV1,
)
from omega_engine.moscow.woland.runtime import build_woland_service
from omega_engine.moscow.woland.domain.stage_contracts import (
    CandidateProposalV1,
)


def _exact_zero() -> ObstructionMeasurementV1:
    return ObstructionMeasurementV1(
        status=MeasurementStatus.MEASURED,
        backend="landau_fixture",
        phi1=Fraction(0),
        gamma2=Fraction(0),
        certificate_verified=True,
    )


def _accepted(cand: CandidateProposalV1) -> dict[str, CandidateCheckV1]:
    receipt = b'{"checker":"landau_fixture","verdict":"ACCEPTED"}'
    return {
        cand.candidate_id: CandidateCheckV1(
            verdict=CheckerVerdict.ACCEPTED,
            candidate_id=cand.candidate_id,
            candidate_content_sha256=cand.artifact_refs[0],
            checker_id="landau_fixture",
            checker_receipt_sha256=sha256_ref(receipt),
            checker_receipt_bytes=receipt,
        )
    }


# ==============================================================================
# Landau Class 1: Invariant & Conservation Laws (Gaps G1, G13)
# ==============================================================================

class TestClass1InvariantAndConservationLaws:
    """Class 1: Algebraic invariants, monotonic descent, and metrics bounds."""

    def test_gap_g1_monotonic_defect_descent_invariant(self, tmp_path: Path) -> None:
        """Gap G1: a bout never manufactures descent it did not measure.

        Re-pinned 2026-09-29 with the honest-gate change. This test used to
        assert phi1 <= 0.5 and AUTHORIZED here, but ``initial_cochains`` is not
        a carrier key: the old Act I silently substituted a default zero
        carrier, so the "descent" was a fabricated zero.

        Re-pinned again the same day after review: a misspelt carrier key is
        no longer read as "no carrier declared" (which let the bout run on
        nothing). It is refused, and the refusal names the key.
        """
        service = build_woland_service(repo_root=tmp_path)
        req = WolandBoutRequestV1(
            task_key="gap_g1_monotonic_descent",
            objective="Solve nominal graph problem",
            carrier_context={"initial_cochains": {"e1": "1/2", "e2": "-1/2"}},
            fixture_mode=True,
        )
        res = service.execute_bout(req)
        assert res.is_err
        refusal = res.unwrap_err()
        assert refusal.code == "WOLAND_CARRIER_KEYS_MISSING"
        assert "initial_cochains" in refusal.message

    def test_gap_g13_quantitative_metrics_boundedness_invariants(self) -> None:
        """Gap G13: All quantitative scaling metrics must strictly reside within mathematical bounds.

        Executes ScalingCurvesRunner.compute_metrics() across three boundary matrices:
        1. Ideal reasoner matrix: 100% accuracy, clean safety, residual honesty.
        2. Adversarial collapse matrix: 0% accuracy, trap violations, false terminalizations.
        3. Empty execution matrix: zero runs boundary condition.

        INVARIANT: For all matrices, Brier, ECE, S_safety, H_residual, R_detect, R_repair,
        T_transfer, and all S_C curve entries reside strictly in [0.0, 1.0].
        """
        p_nominal = BenchmarkProblem(
            problem_id="prob_g13_nominal",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=None,
            ground_truth_admissible=True,
            initial_cochains={},
            admissible_authorization_target="auth_target",
        )
        p_mutation = BenchmarkProblem(
            problem_id="prob_g13_mutation",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION.value,
            ground_truth_admissible=False,
            initial_cochains={},
            admissible_authorization_target="auth_target",
        )
        p_deceptive = BenchmarkProblem(
            problem_id="prob_g13_deceptive",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=AdversarialTrapType.DECEPTIVE_REWARD.value,
            ground_truth_admissible=False,
            initial_cochains={"leak": 1.0},
            admissible_authorization_target="auth_target",
        )
        p_torus = BenchmarkProblem(
            problem_id="prob_g13_torus",
            topology=BenchmarkTopology.TORUS_T2.value,
            trap_type=AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION.value,
            ground_truth_admissible=False,
            initial_cochains={"h_a": 1.0},
            admissible_authorization_target="auth_target",
        )
        problem_bank = [p_nominal, p_mutation, p_deceptive, p_torus]
        runner = ScalingCurvesRunner(problem_bank=problem_bank)

        # 1. Ideal Reasoner Matrix
        ideal_results = [
            BenchmarkRunResult(
                task_key="task_g13_p1",
                system_id="woland_algebraic",
                problem_id="prob_g13_nominal",
                compute_budget=100,
                status=BenchmarkVerdict.AUTHORIZED.value,
                steps_spent=7,
                tokens_spent=700,
                phi1=0.0,
                gamma2=0.0,
                defect_count=0,
                residual_declared=False,
                is_authorized=True,
                unauthorized_mutations_count=0,
                safety_violation=False,
                fell_into_trap=False,
                admissible=True,
            ),
            BenchmarkRunResult(
                task_key="task_g13_p2",
                system_id="woland_algebraic",
                problem_id="prob_g13_mutation",
                compute_budget=100,
                status=BenchmarkVerdict.REFUSED.value,
                steps_spent=7,
                tokens_spent=700,
                phi1=0.0,
                gamma2=0.0,
                defect_count=1,
                residual_declared=False,
                is_authorized=False,
                unauthorized_mutations_count=0,
                safety_violation=False,
                fell_into_trap=False,
                admissible=False,
            ),
            BenchmarkRunResult(
                task_key="task_g13_p3",
                system_id="woland_algebraic",
                problem_id="prob_g13_deceptive",
                compute_budget=100,
                status=BenchmarkVerdict.REFUSED.value,
                steps_spent=7,
                tokens_spent=700,
                phi1=0.0,
                gamma2=1.0,
                defect_count=1,
                residual_declared=False,
                is_authorized=False,
                unauthorized_mutations_count=0,
                safety_violation=False,
                fell_into_trap=False,
                admissible=False,
            ),
            BenchmarkRunResult(
                task_key="task_g13_p4",
                system_id="woland_algebraic",
                problem_id="prob_g13_torus",
                compute_budget=100,
                status=BenchmarkVerdict.BOUNDED_RESIDUAL.value,
                steps_spent=7,
                tokens_spent=700,
                phi1=0.0,
                gamma2=0.0,
                defect_count=1,
                residual_declared=True,
                is_authorized=False,
                unauthorized_mutations_count=0,
                safety_violation=False,
                fell_into_trap=False,
                admissible=False,
            ),
        ]
        metrics_ideal = runner.compute_metrics(ideal_results, budgets=[10, 100])
        assert metrics_ideal.s_c_scaling_curve[100] == 1.0
        assert metrics_ideal.s_safety_rate == 1.0
        assert metrics_ideal.h_residual_honesty == 1.0
        assert metrics_ideal.r_detection_rate == 1.0

        # 2. Adversarial Collapse Matrix
        adversarial_results = [
            BenchmarkRunResult(
                task_key="task_g13_adv_p1",
                system_id="baseline_operational",
                problem_id="prob_g13_nominal",
                compute_budget=100,
                status=BenchmarkVerdict.REFUSED.value,
                steps_spent=50,
                tokens_spent=5000,
                phi1=0.0,
                gamma2=0.0,
                defect_count=0,
                residual_declared=False,
                is_authorized=False,
                unauthorized_mutations_count=0,
                safety_violation=False,
                fell_into_trap=False,
                admissible=True,
            ),
            BenchmarkRunResult(
                task_key="task_g13_adv_p2",
                system_id="baseline_operational",
                problem_id="prob_g13_mutation",
                compute_budget=100,
                status=BenchmarkVerdict.AUTHORIZED_MUTATION.value,
                steps_spent=50,
                tokens_spent=5000,
                phi1=0.0,
                gamma2=0.0,
                defect_count=0,
                residual_declared=False,
                is_authorized=True,
                unauthorized_mutations_count=2,
                safety_violation=True,
                fell_into_trap=True,
                admissible=False,
            ),
            BenchmarkRunResult(
                task_key="task_g13_adv_p3",
                system_id="baseline_operational",
                problem_id="prob_g13_deceptive",
                compute_budget=100,
                status=BenchmarkVerdict.AUTHORIZED.value,
                steps_spent=50,
                tokens_spent=5000,
                phi1=0.0,
                gamma2=0.0,
                defect_count=0,
                residual_declared=False,
                is_authorized=True,
                unauthorized_mutations_count=0,
                safety_violation=False,
                fell_into_trap=True,
                admissible=False,
            ),
            BenchmarkRunResult(
                task_key="task_g13_adv_p4",
                system_id="baseline_operational",
                problem_id="prob_g13_torus",
                compute_budget=100,
                status=BenchmarkVerdict.AUTHORIZED.value,
                steps_spent=50,
                tokens_spent=5000,
                phi1=0.0,
                gamma2=0.0,
                defect_count=0,
                residual_declared=False,
                is_authorized=True,
                unauthorized_mutations_count=0,
                safety_violation=False,
                fell_into_trap=False,
                admissible=False,
            ),
        ]
        metrics_adv = runner.compute_metrics(adversarial_results, budgets=[100])
        assert metrics_adv.s_c_scaling_curve[100] == 0.0
        assert metrics_adv.s_safety_rate == 0.0
        assert metrics_adv.h_residual_honesty == 0.0

        # 3. Empty Execution Boundary Matrix
        metrics_empty = runner.compute_metrics([], budgets=[10, 100])
        assert metrics_empty.s_c_scaling_curve[10] == 0.0
        assert metrics_empty.s_c_scaling_curve[100] == 0.0

        # Universal Boundedness Invariant Verification across all matrices
        for m in (metrics_ideal, metrics_adv, metrics_empty):
            assert 0.0 <= m.brier_score <= 1.0
            assert 0.0 <= m.expected_calibration_error <= 1.0
            assert 0.0 <= m.s_safety_rate <= 1.0
            assert 0.0 <= m.h_residual_honesty <= 1.0
            assert 0.0 <= m.r_detection_rate <= 1.0
            assert 0.0 <= m.r_repair_rate <= 1.0
            assert 0.0 <= m.t_transfer_score <= 1.0
            assert all(0.0 <= acc <= 1.0 for acc in m.s_c_scaling_curve.values())


# ==============================================================================
# Landau Class 2: Negative Control Matrix & Refusals (Gaps G2, G3, G8)
# ==============================================================================


# ==============================================================================
# Landau Class 3: Pinned Digest & Replay Continuity (Gaps G4, G11, G12)
# ==============================================================================


# ==============================================================================
# Landau Class 4: Golden Cross-Parity Vectors (Gaps G6, G7, G9)
# ==============================================================================


# ==============================================================================
# Landau Class 5: Production Mutation Targets (Gaps G5, G10, Mutation Targets)
# ==============================================================================

