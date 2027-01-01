"""Targeted tests for OEOS Governed Agentic Program records.

Verifies:
- RoutePlanV1 and SkillUseEventV1 lifecycle chains
- HarnessRunReceiptV1 terminal sealing
- ExperienceRecordV1 projected from sealed receipts
- MemoryQueryV1, MemoryHitV1, MemoryIndexReceiptV1
- Solver Arena records (CompetitorSpecV1, CorpusManifestV1, TrialReceiptV1,
  ScorecardV1, RoutingPolicyProposalV1, AdmittedPolicyV1)
- OeosHostAdapter integration for governed lifecycle operations

AuthorityEffect: None.
"""

from __future__ import annotations

import json

import pytest

from omega_engine_operating_system.adapters.oeos_host import (
    OeosHostAdapter,
)
from omega_engine_operating_system.domain.arena import (
    AdmittedPolicyV1,
    CompetitorSpecV1,
    CorpusManifestV1,
    RoutingPolicyProposalV1,
    ScorecardV1,
    TrialReceiptV1,
)
from omega_engine_operating_system.domain.experience import (
    ExperienceRecordV1,
    MemoryHitV1,
    MemoryIndexReceiptV1,
    MemoryQueryV1,
)
from omega_engine_operating_system.domain.receipt import HarnessRunReceiptV1
from omega_engine_operating_system.domain.route import (
    RoutePlanV1,
    SkillUseEventV1,
    SkillUsePhaseV1,
    verify_skill_lifecycle_chain,
)
from omega_engine_operating_system.domain.task import (
    TaskInvariantError,
    TaskStateV1,
)

SAMPLE_DIGEST_A = "sha256:" + ("a" * 64)
SAMPLE_DIGEST_B = "sha256:" + ("b" * 64)
SAMPLE_DIGEST_C = "sha256:" + ("c" * 64)
SAMPLE_DIGEST_D = "sha256:" + ("d" * 64)
GENESIS_DIGEST = "sha256:" + ("0" * 64)
TS_1 = "2026-10-01T21:00:00.000000Z"
TS_2 = "2026-10-01T21:05:00.000000Z"
TS_3 = "2026-10-01T21:10:00.000000Z"
TS_EXP = "2026-10-02T21:00:00.000000Z"


# ============================================================================
# RoutePlanV1 Tests
# ============================================================================


def test_route_plan_valid_and_canonical_roundtrip() -> None:
    plan = RoutePlanV1.create(
        route_plan_id="route-plan-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        selected_route="route.solver.exact",
        candidate_routes=("route.solver.exact", "route.solver.heuristic"),
        policy_digest=SAMPLE_DIGEST_C,
        created_at_utc=TS_1,
    )
    assert plan.route_plan_id == "route-plan-001"
    assert plan.canonical_digest.startswith("sha256:")

    canonical = plan.to_canonical()
    restored = RoutePlanV1.from_canonical(canonical)
    assert restored == plan
    assert restored.canonical_digest == plan.canonical_digest


def test_route_plan_rejects_selected_route_not_in_candidates() -> None:
    with pytest.raises(TaskInvariantError) as exc_info:
        RoutePlanV1.create(
            route_plan_id="route-plan-002",
            task_id="task-001",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            selected_route="route.unknown",
            candidate_routes=("route.solver.exact", "route.solver.heuristic"),
            policy_digest=SAMPLE_DIGEST_C,
            created_at_utc=TS_1,
        )
    assert exc_info.value.code == "SELECTED_ROUTE_NOT_CANDIDATE"


def test_route_plan_rejects_unsorted_or_duplicate_candidates() -> None:
    with pytest.raises(TaskInvariantError) as exc_info:
        RoutePlanV1.create(
            route_plan_id="route-plan-003",
            task_id="task-001",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            selected_route="route.solver.exact",
            candidate_routes=("route.solver.heuristic", "route.solver.exact"),
            policy_digest=SAMPLE_DIGEST_C,
            created_at_utc=TS_1,
        )
    assert exc_info.value.code == "INVALID_CANDIDATE_ROUTES"


# ============================================================================
# SkillUseEventV1 Lifecycle Tests
# ============================================================================


def test_skill_use_monotonic_lifecycle_chain() -> None:
    ev_selected = SkillUseEventV1.create_genesis(
        event_id="skill-ev-001",
        task_id="task-001",
        skill_id="governance-exact-solvers",
        phase=SkillUsePhaseV1.SELECTED,
        evidence_digest=SAMPLE_DIGEST_A,
        created_at_utc=TS_1,
    )
    assert ev_selected.previous_event_digest == GENESIS_DIGEST
    assert ev_selected.sequence == 1

    ev_bound = SkillUseEventV1.create_child(
        parent=ev_selected,
        event_id="skill-ev-002",
        phase=SkillUsePhaseV1.CONTEXT_BOUND,
        evidence_digest=SAMPLE_DIGEST_B,
        created_at_utc=TS_2,
    )
    assert ev_bound.previous_event_digest == ev_selected.canonical_digest
    assert ev_bound.sequence == 2

    ev_invoked = SkillUseEventV1.create_child(
        parent=ev_bound,
        event_id="skill-ev-003",
        phase=SkillUsePhaseV1.INVOKED,
        evidence_digest=SAMPLE_DIGEST_C,
        created_at_utc=TS_3,
    )
    assert ev_invoked.sequence == 3

    terminal_phase = verify_skill_lifecycle_chain(
        (ev_selected, ev_bound, ev_invoked)
    )
    assert terminal_phase == SkillUsePhaseV1.INVOKED


def test_skill_use_chain_rejects_skipped_phase() -> None:
    ev_selected = SkillUseEventV1.create_genesis(
        event_id="skill-ev-001",
        task_id="task-001",
        skill_id="governance-exact-solvers",
        phase=SkillUsePhaseV1.SELECTED,
        evidence_digest=SAMPLE_DIGEST_A,
        created_at_utc=TS_1,
    )
    # Skipping CONTEXT_BOUND straight to INVOKED
    with pytest.raises(TaskInvariantError) as exc_info:
        SkillUseEventV1.create_child(
            parent=ev_selected,
            event_id="skill-ev-002",
            phase=SkillUsePhaseV1.INVOKED,
            evidence_digest=SAMPLE_DIGEST_B,
            created_at_utc=TS_2,
        )
    assert exc_info.value.code == "ILLEGAL_SKILL_PHASE_TRANSITION"


# ============================================================================
# HarnessRunReceiptV1 Tests
# ============================================================================


def test_harness_run_receipt_requires_terminal_state() -> None:
    receipt = HarnessRunReceiptV1.create(
        receipt_id="receipt-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        route_plan_digest=SAMPLE_DIGEST_C,
        terminal_state=TaskStateV1.COMPLETED,
        event_chain_tip=SAMPLE_DIGEST_D,
        inner_receipt_digests=(SAMPLE_DIGEST_A, SAMPLE_DIGEST_B),
        verification_result_digest=SAMPLE_DIGEST_C,
        sealed_at_utc=TS_1,
    )
    assert receipt.terminal_state == TaskStateV1.COMPLETED
    assert receipt.canonical_digest.startswith("sha256:")

    # Non-terminal state must be rejected
    with pytest.raises(TaskInvariantError) as exc_info:
        HarnessRunReceiptV1.create(
            receipt_id="receipt-002",
            task_id="task-001",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            route_plan_digest=SAMPLE_DIGEST_C,
            terminal_state=TaskStateV1.RUNNING,
            event_chain_tip=SAMPLE_DIGEST_D,
            inner_receipt_digests=(SAMPLE_DIGEST_A, SAMPLE_DIGEST_B),
            verification_result_digest=SAMPLE_DIGEST_C,
            sealed_at_utc=TS_1,
        )
    assert exc_info.value.code == "NON_TERMINAL_STATE"


# ============================================================================
# Experience Memory Domain Tests
# ============================================================================


def test_experience_record_projected_from_receipt() -> None:
    receipt = HarnessRunReceiptV1.create(
        receipt_id="receipt-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        route_plan_digest=SAMPLE_DIGEST_C,
        terminal_state=TaskStateV1.COMPLETED,
        event_chain_tip=SAMPLE_DIGEST_D,
        inner_receipt_digests=(),
        verification_result_digest=SAMPLE_DIGEST_C,
        sealed_at_utc=TS_1,
    )

    exp = ExperienceRecordV1.project_from_receipt(
        receipt=receipt,
        experience_id="exp-001",
        task_family="family.solver.exact",
        redaction_profile_digest=SAMPLE_DIGEST_B,
        redacted_summary="Executed exact rational contraction with zero residual error.",
        observed_capabilities=("cap.solver.exact",),
        projected_at_utc=TS_2,
    )
    assert exp.experience_id == "exp-001"
    assert exp.receipt_digest == receipt.canonical_digest
    assert exp.authority_effect == "None"

    # Canonical round-trip
    canonical = exp.to_canonical()
    restored = ExperienceRecordV1.from_canonical(canonical)
    assert restored == exp


def test_experience_record_rejects_credential_leak() -> None:
    receipt = HarnessRunReceiptV1.create(
        receipt_id="receipt-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        route_plan_digest=SAMPLE_DIGEST_C,
        terminal_state=TaskStateV1.COMPLETED,
        event_chain_tip=SAMPLE_DIGEST_D,
        inner_receipt_digests=(),
        verification_result_digest=SAMPLE_DIGEST_C,
        sealed_at_utc=TS_1,
    )

    with pytest.raises(TaskInvariantError) as exc_info:
        ExperienceRecordV1.project_from_receipt(
            receipt=receipt,
            experience_id="exp-002",
            task_family="family.solver.exact",
            redaction_profile_digest=SAMPLE_DIGEST_B,
            redacted_summary="Discovered token ghp_ABC1234567890 in logs",
            observed_capabilities=(),
            projected_at_utc=TS_2,
        )
    assert exc_info.value.code == "MEMORY_REDACTION_REFUSED"


def test_memory_hit_exact_rational_score() -> None:
    hit = MemoryHitV1.create(
        hit_id="hit-001",
        experience_id="exp-001",
        record_digest=SAMPLE_DIGEST_A,
        score_numerator=3,
        score_denominator=4,
        source_receipt_digest=SAMPLE_DIGEST_B,
        redaction_profile_digest=SAMPLE_DIGEST_C,
        retrieved_at_utc=TS_1,
    )
    assert hit.score_numerator == 3
    assert hit.score_denominator == 4

    # Score > 1 must be refused
    with pytest.raises(TaskInvariantError) as exc_info:
        MemoryHitV1.create(
            hit_id="hit-002",
            experience_id="exp-001",
            record_digest=SAMPLE_DIGEST_A,
            score_numerator=5,
            score_denominator=4,
            source_receipt_digest=SAMPLE_DIGEST_B,
            redaction_profile_digest=SAMPLE_DIGEST_C,
            retrieved_at_utc=TS_1,
        )
    assert exc_info.value.code == "INVALID_SCORE"


def test_memory_index_receipt_count_mismatch() -> None:
    with pytest.raises(TaskInvariantError) as exc_info:
        MemoryIndexReceiptV1.create(
            index_receipt_id="idx-001",
            index_digest=SAMPLE_DIGEST_A,
            source_receipt_digests=(SAMPLE_DIGEST_B, SAMPLE_DIGEST_C),
            record_count=1,  # Mismatch: 1 != 2
            indexed_at_utc=TS_1,
        )
    assert exc_info.value.code == "RECORD_COUNT_MISMATCH"


def test_memory_query_validation() -> None:
    query = MemoryQueryV1.create(
        query_id="query-001",
        task_family="family.solver.exact",
        query_digest=SAMPLE_DIGEST_A,
        limit=20,
        created_at_utc=TS_1,
    )
    assert query.query_id == "query-001"
    assert query.limit == 20
    assert query.canonical_digest.startswith("sha256:")

    # Limit <= 0 rejected
    with pytest.raises(TaskInvariantError) as exc_info:
        MemoryQueryV1.create(
            query_id="query-002",
            task_family="family.solver.exact",
            query_digest=SAMPLE_DIGEST_A,
            limit=0,
            created_at_utc=TS_1,
        )
    assert exc_info.value.code == "INVALID_FIELD"


# ============================================================================
# Solver Arena Domain Tests
# ============================================================================


def test_competitor_and_trial_receipt() -> None:
    comp = CompetitorSpecV1.create(
        competitor_id="comp-001",
        implementation_digest=SAMPLE_DIGEST_A,
        lineage_digest=SAMPLE_DIGEST_B,
        route_digest=SAMPLE_DIGEST_C,
        budget_microunits=100_000,
        anti_skill_digests=(SAMPLE_DIGEST_D,),
        created_at_utc=TS_1,
    )
    assert comp.competitor_id == "comp-001"

    corpus = CorpusManifestV1.create(
        manifest_id="corpus-001",
        corpus_name="coda.benchmark.level1",
        case_count=50,
        cases_digest=SAMPLE_DIGEST_B,
        is_holdout=True,
        created_at_utc=TS_1,
    )
    assert corpus.is_holdout is True

    trial = TrialReceiptV1.create(
        trial_id="trial-001",
        competitor_id=comp.competitor_id,
        corpus_manifest_digest=corpus.canonical_digest,
        passed_case_count=48,
        total_case_count=50,
        trial_evidence_digest=SAMPLE_DIGEST_C,
        completed_at_utc=TS_2,
    )
    assert trial.passed_case_count == 48

    scorecard = ScorecardV1.create(
        scorecard_id="scorecard-001",
        trial_receipt_digests=(trial.canonical_digest,),
        pareto_rank=1,
        evaluated_at_utc=TS_3,
    )
    assert scorecard.pareto_rank == 1


def test_routing_policy_proposal_cannot_self_admit() -> None:
    proposal = RoutingPolicyProposalV1.create(
        proposal_id="proposal-001",
        scorecard_digest=SAMPLE_DIGEST_A,
        candidate_policy_digest=SAMPLE_DIGEST_B,
        proposed_at_utc=TS_1,
        expires_at_utc=TS_EXP,
    )
    assert proposal.is_admitted is False

    # Attempting to construct with is_admitted=True must be rejected
    with pytest.raises(TaskInvariantError) as exc_info:
        RoutingPolicyProposalV1(
            proposal_id="proposal-002",
            scorecard_digest=SAMPLE_DIGEST_A,
            candidate_policy_digest=SAMPLE_DIGEST_B,
            proposed_at_utc=TS_1,
            expires_at_utc=TS_EXP,
            is_admitted=True,
        )
    assert exc_info.value.code == "ARENA_POLICY_REFUSED"


def test_admitted_policy_requires_human_approver_urn() -> None:
    policy = AdmittedPolicyV1.create(
        policy_id="policy-001",
        proposal_digest=SAMPLE_DIGEST_A,
        admitted_policy_digest=SAMPLE_DIGEST_B,
        human_approver_urn="urn:human:sec-lead-01",
        admitted_at_utc=TS_1,
        expires_at_utc=TS_EXP,
    )
    assert policy.human_approver_urn == "urn:human:sec-lead-01"

    # Rejection of machine or agent URN
    with pytest.raises(TaskInvariantError) as exc_info:
        AdmittedPolicyV1.create(
            policy_id="policy-002",
            proposal_digest=SAMPLE_DIGEST_A,
            admitted_policy_digest=SAMPLE_DIGEST_B,
            human_approver_urn="urn:agent:auto-planner",
            admitted_at_utc=TS_1,
            expires_at_utc=TS_EXP,
        )
    assert exc_info.value.code == "ARENA_POLICY_REFUSED"


# ============================================================================
# OeosHostAdapter Integration Tests
# ============================================================================


def test_oeos_host_adapter_route_plan_and_receipt_actions() -> None:
    adapter = OeosHostAdapter()

    plan = RoutePlanV1.create(
        route_plan_id="route-plan-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        selected_route="route.solver.exact",
        candidate_routes=("route.solver.exact", "route.solver.heuristic"),
        policy_digest=SAMPLE_DIGEST_C,
        created_at_utc=TS_1,
    )

    req_bytes = json.dumps(
        {
            "action": "validate_route_plan",
            "route_plan": plan.to_canonical(),
        }
    ).encode("utf-8")

    result = adapter.execute_host_request(req_bytes)
    assert result.is_err
    assert result.unwrap_err().code == "HOST_REQUEST_REFUSED"
    resp = adapter.audit_log[-1]["response"]
    assert resp["status"] == "REFUSED"
    assert resp["status"] != "ACCEPTED"
    assert resp["reason"] == "request was parsed and not admitted"
    assert resp["route_plan_id"] == "route-plan-001"
    assert resp["canonical_digest"] == plan.canonical_digest


def test_oeos_host_adapter_refuses_self_admitted_proposal() -> None:
    adapter = OeosHostAdapter()

    bad_proposal_data = {
        "proposal_id": "proposal-bad",
        "scorecard_digest": SAMPLE_DIGEST_A,
        "candidate_policy_digest": SAMPLE_DIGEST_B,
        "proposed_at_utc": TS_1,
        "expires_at_utc": TS_EXP,
        "is_admitted": True,
        "schema": "omega.oeos.routing-policy-proposal.v1",
        "authority_effect": "None",
    }

    req_bytes = json.dumps(
        {
            "action": "verify_policy_proposal",
            "proposal": bad_proposal_data,
        }
    ).encode("utf-8")

    result = adapter.execute_host_request(req_bytes)
    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "ARENA_POLICY_REFUSED"
    assert "self-admit" in refusal.message
