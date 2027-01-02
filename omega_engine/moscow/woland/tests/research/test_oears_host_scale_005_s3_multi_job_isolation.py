"""SCALE-005 S3 — multi-job isolation + shared budget."""

from __future__ import annotations

import pytest

from omega_engine_woland.use_cases.research.multi_job_isolation import (
    AUTHORITY_EFFECT,
    BatchJobRequest,
    MultiJobIsolationBoard,
    MultiJobIsolationError,
)


def test_admit_batch_isolated_paths() -> None:
    board = MultiJobIsolationBoard(max_concurrent=2, shared_budget_microusd=500_000)
    rec = board.admit_batch(
        [
            BatchJobRequest(
                "cargo",
                "omega_engine",
                "cargo test -j 1 -p omega_contracts",
                100_000,
            ),
            BatchJobRequest(
                "lake",
                "omega_engine/lean4",
                "lake build PaperPO000",
                100_000,
            ),
        ],
        campaign_id="c1",
    )
    assert rec.status == "ADMITTED"
    assert len(rec.job_receipts) == 2
    assert rec.spent_microusd == 200_000
    assert rec.authority_effect == AUTHORITY_EFFECT
    assert rec.claims_global_green is False


def test_duplicate_work_path_refused() -> None:
    board = MultiJobIsolationBoard(max_concurrent=3, shared_budget_microusd=1_000_000)
    with pytest.raises(MultiJobIsolationError, match="isolation"):
        board.admit_batch(
            [
                BatchJobRequest("cargo", "omega_engine", "a", 1),
                BatchJobRequest("cargo", "omega_engine", "b", 1),
            ]
        )


def test_over_max_concurrent_refused() -> None:
    board = MultiJobIsolationBoard(max_concurrent=1, shared_budget_microusd=1_000_000)
    with pytest.raises(MultiJobIsolationError, match="max_concurrent"):
        board.admit_batch(
            [
                BatchJobRequest("cargo", "omega_engine", "a", 1),
                BatchJobRequest("lake", "omega_engine/lean4", "b", 1),
            ]
        )


def test_over_budget_preflight() -> None:
    board = MultiJobIsolationBoard(max_concurrent=2, shared_budget_microusd=100)
    with pytest.raises(MultiJobIsolationError, match="budget"):
        board.admit_batch(
            [
                BatchJobRequest("cargo", "omega_engine", "a", 80),
                BatchJobRequest("lake", "omega_engine/lean4", "b", 80),
            ]
        )


def test_sticky_cost_kill() -> None:
    board = MultiJobIsolationBoard(max_concurrent=2, shared_budget_microusd=1_000_000)
    rec = board.admit_batch(
        [
            BatchJobRequest("panel", "omega_engine_woland", "p1", 10),
            BatchJobRequest("panel", "omega_engine_py", "p2", 10),
        ]
    )
    killed = board.cost_kill_campaign(rec)
    assert killed.status == "COST_KILLED"
    assert all(j.status == "COST_KILLED" for j in killed.job_receipts)
