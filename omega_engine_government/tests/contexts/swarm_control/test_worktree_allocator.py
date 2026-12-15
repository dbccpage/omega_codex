from __future__ import annotations

import pytest

from omega_engine_governance.infrastructure.swarm_control.worktree_allocator import (
    AllocatorError,
    WorktreeRegistry,
)


def test_wrong_sha_fails():
    reg = WorktreeRegistry()
    with pytest.raises(AllocatorError) as e:
        reg.allocate(
            worktree_id="w1",
            path="C:/tmp/wt",
            branch="b",
            epoch_sha="dead",
            known_main_shas={"abcd"},
            primary_main_path="C:/repo",
        )
    assert e.value.residual == "EPOCH_NOT_ON_ORIGIN_MAIN"


def test_happy():
    reg = WorktreeRegistry()
    e = reg.allocate(
        worktree_id="w1",
        path="C:/tmp/wt",
        branch="b",
        epoch_sha="abcd",
        known_main_shas={"abcd"},
        primary_main_path="C:/repo",
    )
    assert e["epoch_sha"] == "abcd"
    assert e["worktree_id"] == "w1"


def test_main_dot_alias_refused():
    """P1: C:/repo/. is not a distinct worktree from C:/repo."""
    reg = WorktreeRegistry()
    with pytest.raises(AllocatorError) as e:
        reg.allocate(
            worktree_id="w1",
            path="C:/repo/.",
            branch="b",
            epoch_sha="abcd",
            known_main_shas={"abcd"},
            primary_main_path="C:/repo",
        )
    assert e.value.residual == "MAIN_IS_LEDGER"
