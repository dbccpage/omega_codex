from __future__ import annotations

from omega_engine_governance.domain.swarm_control.evidence_freshness_rebind import (
    EvidenceFreshnessState,
    assess_evidence_freshness,
)


def test_assess_evidence_freshness_clean_match() -> None:
    assessment = assess_evidence_freshness(
        obligation_id="test_suite_1",
        bound_head="commit_alpha",
        observed_head="commit_alpha",
    )
    assert assessment.state == EvidenceFreshnessState.FRESH
    assert assessment.is_usable_for_gate is True


def test_assess_evidence_freshness_head_moved() -> None:
    assessment = assess_evidence_freshness(
        obligation_id="test_suite_1",
        bound_head="commit_alpha",
        observed_head="commit_beta",
    )
    assert assessment.state == EvidenceFreshnessState.STALE_AFTER_HEAD_CHANGE
    assert assessment.is_usable_for_gate is False


def test_assess_evidence_freshness_rebased() -> None:
    assessment = assess_evidence_freshness(
        obligation_id="test_suite_1",
        bound_head="commit_alpha",
        observed_head="commit_alpha",
        is_rebased=True,
    )
    assert assessment.state == EvidenceFreshnessState.STALE_AFTER_REBASE
    assert assessment.is_usable_for_gate is False


def test_assess_evidence_freshness_reconciled() -> None:
    assessment = assess_evidence_freshness(
        obligation_id="test_suite_1",
        bound_head="commit_alpha",
        observed_head="commit_alpha",
        is_reconciled=True,
    )
    assert assessment.state == EvidenceFreshnessState.NOT_RERUN_AFTER_RECONCILIATION
    assert assessment.is_usable_for_gate is False
