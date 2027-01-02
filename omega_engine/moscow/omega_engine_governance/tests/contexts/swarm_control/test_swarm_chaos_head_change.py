from __future__ import annotations

from omega_engine_governance.domain.swarm_control.chaos_falsifiers import (
    evaluate_chaos_head_change,
)
from omega_engine_governance.domain.swarm_control.evidence_freshness_rebind import (
    EvidenceFreshnessState,
)


def test_swarm_chaos_head_change_invalidates() -> None:
    assessment = evaluate_chaos_head_change(
        candidate_id="cand_chaos_1",
        bound_head="head_initial",
        drifted_head="head_drifted_during_review",
    )
    assert assessment.state == EvidenceFreshnessState.STALE_AFTER_HEAD_CHANGE
    assert assessment.is_usable_for_gate is False
