from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.merge_mutex import (
    MergeMutexHeldError,
    MergeMutexInvalidTokenError,
    MergeMutexState,
    MergeMutexStatus,
)


def test_merge_mutex_acquire_and_release() -> None:
    mutex = MergeMutexState()
    assert mutex.is_locked(current_epoch=100.0) is False

    token = mutex.acquire(holder_id="pr_101", current_epoch=100.0, ttl_seconds=60.0)
    assert token.status == MergeMutexStatus.LOCKED
    assert token.holder_id == "pr_101"
    assert mutex.is_locked(current_epoch=120.0) is True

    # Attempting second acquire while held raises MergeMutexHeldError
    with pytest.raises(MergeMutexHeldError, match="currently held"):
        mutex.acquire(holder_id="pr_102", current_epoch=120.0)

    # Release by valid token
    assert mutex.release(token, current_epoch=130.0) is True
    assert mutex.is_locked(current_epoch=130.0) is False


def test_merge_mutex_stale_recovery() -> None:
    mutex = MergeMutexState()
    token = mutex.acquire(holder_id="crashed_pr", current_epoch=100.0, ttl_seconds=30.0)

    # At epoch 135 (expired), recover stale mutex
    recovered = mutex.recover_stale_mutex(current_epoch=135.0)
    assert recovered is not None
    assert recovered.token_id == token.token_id
    assert recovered.status == MergeMutexStatus.STALE_RECOVERED
    assert mutex.is_locked(current_epoch=135.0) is False


def test_merge_mutex_release_invalid_token_refuses() -> None:
    mutex = MergeMutexState()
    mutex.acquire(holder_id="pr_1", current_epoch=100.0)

    from omega_engine_governance.domain.swarm_control.merge_mutex import MergeMutexToken

    fake_token = MergeMutexToken(
        token_id="fake_id",
        holder_id="pr_1",
        acquired_at_epoch=100.0,
        expires_at_epoch=400.0,
        status=MergeMutexStatus.LOCKED,
    )
    with pytest.raises(MergeMutexInvalidTokenError, match="does not match active mutex token"):
        mutex.release(fake_token, current_epoch=110.0)
