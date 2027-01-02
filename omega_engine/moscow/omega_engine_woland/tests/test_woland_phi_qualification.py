from __future__ import annotations

import hashlib
from dataclasses import replace

import pytest

from omega_engine_operations.domain.rop.result import Err
from omega_engine_woland.profile import (
    AntiSkillGateReceiptV1,
    CandidateProductivityAssessmentV1,
    CohomologyImportBundleV1,
    CohomologyValuationReceiptV1,
    HardGateResultV1,
    ParallelCriticFindingV1,
    PredictionReceiptV1,
    QualificationLadderV1,
    WolandEngineeringResidualV1,
    aggregate_parallel_findings,
    build_supervised_engineering_packet_v1,
    calibrate_prediction,
    candidate_may_advance,
    freeze_woland_evaluator_epoch_v1,
    qualification_receipt_v1,
    select_woland_candidate,
)


def _digest(value: str) -> str:
    return "sha256:" + hashlib.sha256(value.encode("utf-8")).hexdigest()


def _factory(suffix: str = "a"):
    return freeze_woland_evaluator_epoch_v1(
        epoch_name=f"woland-factory-{suffix}",
        weights=(5, 5, 5, 4, 3, 2, 4, 1),
        evidence_rule_ids=("truth", "authority", "test", "replay"),
        implementation_digests=(_digest(f"valuator:{suffix}"),),
        baseline_state_id=_digest(f"baseline:{suffix}"),
    )


def _residual(value: int) -> WolandEngineeringResidualV1:
    return WolandEngineeringResidualV1(
        hard_truth_failures=value,
        authority_failures=value,
        anti_skill_failures=value,
        test_failures=value,
        unresolved_blocking_findings=value,
        missing_acceptance_criteria=value,
        replay_ownership_failures=value,
        resource_overrun_units=value,
    )


def _prediction(key: str, confidence: int = 8_000):
    prediction = PredictionReceiptV1(
        work_packet_id=_digest("work"),
        producer_agent_id=f"producer-{key}",
        prediction_key=key,
        expected_gate_results=("TEST_PASS", "TRUTH_PASS"),
        expected_defect_classes=("NONE_EXPECTED",),
        resource_min_units=1,
        resource_max_units=10,
        bounded_confidence_bps=confidence,
        nonclaims=("Prediction is not evidence.",),
    )
    calibration = calibrate_prediction(
        prediction,
        observed_gate_results=("TEST_PASS", "TRUTH_PASS"),
        observed_defect_classes=("NONE_OBSERVED",),
        actual_resource_units=4,
        observed_success=True,
    )
    return prediction, calibration


def _anti_gates(subject: str = "candidate-subject"):
    return tuple(
        AntiSkillGateReceiptV1(
            stage=stage,
            subject_id=_digest(subject),
            registry_id=_digest("registry"),
            activation_profile_digest=_digest("activation"),
            hit_ids=(),
            disposition="CLEAR",
        )
        for stage in ("PRE_DISPATCH", "POST_PRODUCTION", "PRE_SELECTION", "PRE_SEAL")
    )


def _hard_gates(passed: bool = True):
    return tuple(
        HardGateResultV1(
            gate_id=gate,
            evidence_refs=(_digest(f"gate:{gate}:{passed}"),),
            failed_obligation_refs=(() if passed else (_digest(f"failed:{gate}"),)),
            implementation_digest=_digest(f"gate-implementation:{gate}"),
            independently_recomputed=True,
            passed=passed,
        )
        for gate in ("AUTHORITY", "TEST", "TRUTH")
    )


def _assessment(
    *,
    name: str,
    pre: int,
    post: int,
    criteria: int = 1,
    mutation: int = 1,
    property_witnesses: int = 1,
    findings: int = 1,
    counterexamples: int = 1,
    hidden: int = 0,
    cost: int = 10,
    latency: int = 10,
    hard_pass: bool = True,
    factory=None,
) -> CandidateProductivityAssessmentV1:
    active_factory = factory or _factory()
    candidate_id = _digest(name)
    prediction, calibration = _prediction(name)
    valuation = active_factory.evaluate(
        candidate_id=candidate_id,
        pre=_residual(pre),
        post=_residual(post),
    )
    return CandidateProductivityAssessmentV1(
        candidate_id=candidate_id,
        evaluator_epoch_id=active_factory.epoch.epoch_id,
        hard_gates=_hard_gates(hard_pass),
        anti_skill_gates=_anti_gates(name),
        valuation=valuation,
        prediction=prediction,
        calibration=calibration,
        acceptance_criteria_closed=criteria,
        mutation_witnesses=mutation,
        property_witnesses=property_witnesses,
        adjudicated_findings_resolved=findings,
        retained_counterexamples=counterexamples,
        hidden_counterexamples=hidden,
        resource_cost_units=cost,
        latency_units=latency,
        evidence_refs=(_digest(f"assessment:{name}"),),
    )


def test_frozen_phi_refuses_increase_permits_equality_and_never_selects_least_bad() -> (
    None
):
    factory = _factory()
    decreasing = _assessment(
        name="decreasing", pre=3, post=2, criteria=2, factory=factory
    )
    equal = _assessment(name="equal", pre=2, post=2, criteria=3, factory=factory)
    increasing = _assessment(
        name="increasing", pre=1, post=2, criteria=99, factory=factory
    )
    assert candidate_may_advance(decreasing).is_ok
    assert candidate_may_advance(equal).is_ok
    refused = candidate_may_advance(increasing)
    assert isinstance(refused, Err)
    assert refused.error.code == "WOLAND_PHI_INCREASE_REFUSED"

    selected = select_woland_candidate(
        selector_agent_id="woland",
        epoch=factory.epoch,
        assessments=(decreasing, equal, increasing),
    )
    assert selected.is_ok
    assert selected.value.selected_candidate_id == equal.candidate_id
    assert increasing.candidate_id not in selected.value.frontier_candidate_ids

    held = select_woland_candidate(
        selector_agent_id="woland",
        epoch=factory.epoch,
        assessments=(increasing,),
    )
    assert held.is_ok
    assert held.value.disposition == "HOLD"
    assert held.value.selected_candidate_id == ""

    with pytest.raises(ValueError, match="PASS is not derived"):
        HardGateResultV1(
            gate_id="TRUTH",
            evidence_refs=(_digest("truth-evidence"),),
            failed_obligation_refs=(_digest("truth-failure"),),
            implementation_digest=_digest("truth-gate"),
            independently_recomputed=True,
            passed=True,
        )


def test_hard_gates_counterexample_hiding_and_cross_epoch_comparison_refuse() -> None:
    first_factory = _factory("first")
    second_factory = _factory("second")
    hard_failure = _assessment(
        name="hard-failure",
        pre=2,
        post=1,
        hard_pass=False,
        factory=first_factory,
    )
    hidden = _assessment(
        name="hidden",
        pre=2,
        post=1,
        hidden=1,
        factory=first_factory,
    )
    assert candidate_may_advance(hard_failure).is_err
    assert candidate_may_advance(hidden).is_err

    revalued = _assessment(name="revalued", pre=2, post=1, factory=second_factory)
    cross_epoch = select_woland_candidate(
        selector_agent_id="woland",
        epoch=first_factory.epoch,
        assessments=(hard_failure, revalued),
    )
    assert isinstance(cross_epoch, Err)
    assert "cross-epoch" in cross_epoch.error.message
    with pytest.raises(ValueError, match="canonical lifecycle order"):
        replace(
            hidden,
            anti_skill_gates=tuple(reversed(hidden.anti_skill_gates)),
            assessment_id="",
        )


def test_productivity_order_is_lexicographic_after_hard_admissibility() -> None:
    factory = _factory()
    more_criteria = _assessment(
        name="more-criteria",
        pre=2,
        post=1,
        criteria=4,
        mutation=1,
        cost=100,
        factory=factory,
    )
    more_witnesses = _assessment(
        name="more-witnesses",
        pre=2,
        post=1,
        criteria=3,
        mutation=50,
        cost=1,
        factory=factory,
    )
    selected = select_woland_candidate(
        selector_agent_id="woland",
        epoch=factory.epoch,
        assessments=(more_witnesses, more_criteria),
    )
    assert selected.is_ok
    assert selected.value.selected_candidate_id == more_criteria.candidate_id


def test_cohomology_receipt_requires_every_owned_import_and_witness() -> None:
    with pytest.raises(ValueError, match="finite cover and overlaps"):
        CohomologyImportBundleV1(
            finite_cover_refs=(_digest("cover"),),
            overlap_refs=(),
            coefficient_carrier_ref=_digest("coefficients"),
            coboundary_implementation_digest=_digest("coboundary"),
            residual_cochain_ref=_digest("cochain"),
            exactness_witness_ref=_digest("witness"),
            owner_verification_receipt_ref=_digest("owner-verification"),
            homology_owner_implementation_digest=_digest("homology-owner"),
            higher_operad_owner_implementation_digest=_digest("operad-owner"),
        )
    bundle = CohomologyImportBundleV1(
        finite_cover_refs=(_digest("cover-a"), _digest("cover-b")),
        overlap_refs=(_digest("overlap"),),
        coefficient_carrier_ref=_digest("coefficients"),
        coboundary_implementation_digest=_digest("coboundary"),
        residual_cochain_ref=_digest("cochain"),
        exactness_witness_ref=_digest("witness"),
        owner_verification_receipt_ref=_digest("owner-verification"),
        homology_owner_implementation_digest=_digest("homology-owner"),
        higher_operad_owner_implementation_digest=_digest("operad-owner"),
    )
    receipt = CohomologyValuationReceiptV1(
        import_bundle=bundle,
        owner_valuation_receipt_ref=_digest("owner-valuation"),
    )
    assert "not thereby a cohomology" in receipt.nonclaims[0]


def test_parallel_aggregation_and_serial_qualification_are_deterministic() -> None:
    first = ParallelCriticFindingV1(
        finding_key="ownership",
        critic_agent_id="critic-a",
        statement="Concrete adapter crosses the pure boundary.",
        evidence_ref=_digest("ownership-evidence"),
        blocking=True,
    )
    second = ParallelCriticFindingV1(
        finding_key="replay",
        critic_agent_id="critic-b",
        statement="Replay omits one exact input.",
        evidence_ref=_digest("replay-evidence"),
        blocking=True,
    )
    assert aggregate_parallel_findings((first, second)) == aggregate_parallel_findings(
        (second, first)
    )
    with pytest.raises(ValueError, match="duplicate"):
        aggregate_parallel_findings((first, first))

    n1 = qualification_receipt_v1(
        level="N1",
        evidence_refs=(_digest("n1"),),
        deterministic_replay=True,
    )
    n2 = qualification_receipt_v1(
        level="N2",
        evidence_refs=(_digest("n2"),),
        deterministic_replay=True,
        independent_critics=True,
        completion_order_independent=True,
    )
    n4 = qualification_receipt_v1(
        level="N4",
        evidence_refs=(_digest("n4"),),
        deterministic_replay=True,
        independent_critics=True,
        completion_order_independent=True,
        budget_gate=True,
        race_gate=True,
        duplicate_finding_gate=True,
    )
    with pytest.raises(ValueError, match="serial prefix"):
        QualificationLadderV1((n1, n4))
    ladder = QualificationLadderV1((n1, n2, n4))
    assert ladder.qualified_for_supervised_run


def test_supervised_packet_is_draft_only_and_requires_nonincreasing_phi() -> None:
    factory = _factory()
    assessment = _assessment(
        name="supervised", pre=3, post=1, criteria=3, factory=factory
    )
    n1 = qualification_receipt_v1(
        level="N1",
        evidence_refs=(_digest("n1"),),
        deterministic_replay=True,
    )
    n2 = qualification_receipt_v1(
        level="N2",
        evidence_refs=(_digest("n2"),),
        deterministic_replay=True,
        independent_critics=True,
        completion_order_independent=True,
    )
    n4 = qualification_receipt_v1(
        level="N4",
        evidence_refs=(_digest("n4"),),
        deterministic_replay=True,
        independent_critics=True,
        completion_order_independent=True,
        budget_gate=True,
        race_gate=True,
        duplicate_finding_gate=True,
    )
    ladder = QualificationLadderV1((n1, n2, n4))
    packet = build_supervised_engineering_packet_v1(
        ladder=ladder,
        isolated_worktree_ref=_digest("worktree"),
        patch_ref=_digest("patch"),
        test_refs=(_digest("tests"),),
        finding_refs=(_digest("findings"),),
        valuation=assessment.valuation,
        prediction=assessment.prediction,
        calibration=assessment.calibration,
        anti_skill_gates=assessment.anti_skill_gates,
        uns_ref=_digest("uns"),
        jsonl_ref=_digest("jsonl"),
        draft_pr_text="Draft PR text only; no remote operation is authorized.",
    )
    assert packet.publication_status == "DRAFT_ONLY"
    assert packet.authority_effect == "None"

    increasing = _assessment(name="bad-supervised", pre=1, post=2, factory=factory)
    with pytest.raises(ValueError, match="increasing-Phi"):
        build_supervised_engineering_packet_v1(
            ladder=ladder,
            isolated_worktree_ref=_digest("worktree"),
            patch_ref=_digest("patch"),
            test_refs=(_digest("tests"),),
            finding_refs=(),
            valuation=increasing.valuation,
            prediction=increasing.prediction,
            calibration=increasing.calibration,
            anti_skill_gates=increasing.anti_skill_gates,
            uns_ref=_digest("uns"),
            jsonl_ref=_digest("jsonl"),
            draft_pr_text="Draft only.",
        )
