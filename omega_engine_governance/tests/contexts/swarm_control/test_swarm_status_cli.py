from __future__ import annotations

from omega_engine_governance.domain.swarm_control.swarm_status_reconciliation import (
    SwarmDriftKind,
    reconcile_swarm_status,
)


def test_reconcile_swarm_status_clean_estate() -> None:
    snapshot = reconcile_swarm_status(
        active_packet_ids=["packet_1", "packet_2"],
        active_leases={"lease_1": "packet_1", "lease_2": "packet_2"},
        active_worktrees={"wt_1": "packet_1", "wt_2": "packet_2"},
        open_prs={101: "packet_1", 102: "packet_2"},
        epoch_head="head_hash_123",
    )
    assert len(snapshot.drift_residuals) == 0
    assert len(snapshot.snapshot_digest) == 64
    assert snapshot.epoch_head == "head_hash_123"


def test_reconcile_swarm_status_flags_drift_residuals() -> None:
    snapshot = reconcile_swarm_status(
        active_packet_ids=["packet_1"],
        active_leases={"lease_1": "packet_1", "lease_orphan": "packet_dead"},
        active_worktrees={"wt_1": "packet_1", "wt_detached": "packet_dead"},
        open_prs={101: "packet_1", 999: "packet_dead"},
        epoch_head="head_hash_123",
    )
    assert len(snapshot.drift_residuals) == 3
    kinds = {r.kind for r in snapshot.drift_residuals}
    assert SwarmDriftKind.ORPHAN_LEASE in kinds
    assert SwarmDriftKind.DETACHED_WORKTREE in kinds
    assert SwarmDriftKind.UNBACKED_PR in kinds
