from __future__ import annotations

from omega_engine_governance.domain.swarm_control.swarm_recovery_playbook import (
    RecoveryActionType,
    plan_recovery_from_snapshot,
)
from omega_engine_governance.domain.swarm_control.swarm_status_reconciliation import (
    reconcile_swarm_status,
)


def test_plan_recovery_from_snapshot_dry_run() -> None:
    snapshot = reconcile_swarm_status(
        active_packet_ids=["packet_1"],
        active_leases={"lease_orphan": "packet_dead"},
        active_worktrees={"wt_detached": "packet_dead"},
        open_prs={},
        epoch_head="epoch_123",
    )
    plan = plan_recovery_from_snapshot(snapshot, dry_run=True)
    assert plan.is_dry_run is True
    assert plan.plan_id.startswith("plan:recovery:")
    assert len(plan.actions) == 2
    types = {a.action_type for a in plan.actions}
    assert RecoveryActionType.RELEASE_ORPHAN_LEASE in types
    assert RecoveryActionType.PRUNE_DIRTY_WORKTREE in types
    for action in plan.actions:
        assert action.is_dry_run is True
