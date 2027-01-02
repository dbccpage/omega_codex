"""SCALE-005 S4 — Soviet estate: no auto-resume, path escape, cost kill.

Landau: state invariant → derive failure → kill with real mutation.
AuthorityEffect None. No GlobalGreen.
"""

from __future__ import annotations

import importlib

import pytest

from omega_engine_woland.entrypoints.research.cloud_kill_dispatch import (
    CloudJobSpec,
    CloudKillDispatcher,
    CloudKillDispatchError,
)
from omega_engine_woland.use_cases.research.multi_job_isolation import (
    BatchJobRequest,
    MultiJobIsolationBoard,
    MultiJobIsolationError,
)
from omega_engine_woland.use_cases.research.warm_cache import probe_warm_cache

_SCALE_005_MODULES = (
    "omega_engine_woland.use_cases.research.warm_cache",
    "omega_engine_woland.entrypoints.research.cloud_kill_dispatch",
    "omega_engine_woland.use_cases.research.multi_job_isolation",
)


def test_scale_005_modules_importable() -> None:
    for name in _SCALE_005_MODULES:
        assert importlib.import_module(name) is not None


def test_soviet_no_auto_resume_after_kill() -> None:
    d = CloudKillDispatcher()
    rec = d.admit_and_dispatch(
        CloudJobSpec(
            kind="lake", work_path="omega_engine/lean4", command="lake build X"
        )
    )
    d.kill(rec.job_id)
    with pytest.raises(CloudKillDispatchError, match="auto-resume"):
        d.refuse_auto_resume(rec.job_id)
    # Mutation: constructing with auto_resume=True must die
    with pytest.raises(CloudKillDispatchError):
        CloudJobSpec(
            kind="lake",
            work_path="omega_engine/lean4",
            command="x",
            auto_resume=True,
        )


def test_soviet_path_escape() -> None:
    d = CloudKillDispatcher()
    with pytest.raises(CloudKillDispatchError, match="path escape"):
        d.admit_and_dispatch(
            CloudJobSpec(kind="cargo", work_path="C:/Windows/System32", command="x")
        )


def test_soviet_cost_kill_is_valid_terminal() -> None:
    d = CloudKillDispatcher()
    rec = d.admit_and_dispatch(
        CloudJobSpec(kind="panel", work_path="omega_engine_py", command="p")
    )
    ck = d.cost_kill(rec.job_id)
    assert ck.status == "COST_KILLED"
    assert ck.authority_effect == "None"
    assert ck.claims_global_green is False
    with pytest.raises(CloudKillDispatchError, match="auto-resume"):
        d.refuse_auto_resume(rec.job_id)


def test_soviet_batch_isolation_and_budget() -> None:
    board = MultiJobIsolationBoard(max_concurrent=2, shared_budget_microusd=50)
    with pytest.raises(MultiJobIsolationError):
        board.admit_batch(
            [
                BatchJobRequest("cargo", "omega_engine", "a", 40),
                BatchJobRequest("lake", "omega_engine/lean4", "b", 40),
            ]
        )


def test_soviet_warm_cache_no_global_green() -> None:
    rec = probe_warm_cache()
    assert rec.claims_global_green is False
    assert rec.authority_effect == "None"
    assert rec.shared_target_dir_forbidden is True


def test_soviet_receipts_never_deploy_claim() -> None:
    d = CloudKillDispatcher()
    rec = d.admit_and_dispatch(
        CloudJobSpec(kind="cargo", work_path="omega_engine", command="cargo -V")
    )
    assert rec.deploys_worker is False
    assert any(
        "NOT-DEPLOYED" in x or "NOT_DEPLOYED" in x for x in rec.residual_open_ids
    )
