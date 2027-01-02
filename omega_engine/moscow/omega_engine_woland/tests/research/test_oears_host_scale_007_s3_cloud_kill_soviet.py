"""SCALE-007 S3 — Soviet: cloud kill no-auto-resume (scale stack)."""

from __future__ import annotations

import pytest

from omega_engine_woland.entrypoints.research.cloud_kill_dispatch import (
    CloudJobSpec,
    CloudKillDispatcher,
    CloudKillDispatchError,
)
from omega_engine_woland.use_cases.research.multi_job_isolation import (
    BatchJobRequest,
    MultiJobIsolationBoard,
)


def test_kill_then_no_auto_resume() -> None:
    d = CloudKillDispatcher()
    rec = d.admit_and_dispatch(
        CloudJobSpec(
            kind="lake", work_path="omega_engine/lean4", command="lake build X"
        )
    )
    d.kill(rec.job_id)
    with pytest.raises(CloudKillDispatchError, match="auto-resume"):
        d.refuse_auto_resume(rec.job_id)


def test_auto_resume_on_spec_forbidden() -> None:
    with pytest.raises(CloudKillDispatchError, match="auto_resume"):
        CloudJobSpec(
            kind="cargo",
            work_path="omega_engine",
            command="cargo test -j 1",
            auto_resume=True,
        )


def test_cost_kill_campaign_no_resume() -> None:
    board = MultiJobIsolationBoard(max_concurrent=2, shared_budget_microusd=1_000_000)
    batch = board.admit_batch(
        [
            BatchJobRequest("panel", "omega_engine_py", "p1", 10),
            BatchJobRequest("panel", "omega_engine_woland", "p2", 10),
        ]
    )
    killed = board.cost_kill_campaign(batch)
    assert killed.status == "COST_KILLED"
    for j in killed.job_receipts:
        with pytest.raises(CloudKillDispatchError, match="auto-resume"):
            board.dispatcher.refuse_auto_resume(j.job_id)
