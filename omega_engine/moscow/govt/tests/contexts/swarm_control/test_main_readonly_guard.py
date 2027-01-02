from __future__ import annotations

from omega_engine_governance.domain.swarm_control.main_readonly import (
    guard_write,
)


def test_main_deny():
    r = guard_write("C:/repo/file.py", primary_main_path="C:/repo")
    assert r.allowed is False
    assert r.residual == "MAIN_IS_LEDGER"


def test_worktree_allow():
    r = guard_write(
        "C:/tmp/wt/file.py",
        primary_main_path="C:/repo",
        under_lease_worktree="C:/tmp/wt",
    )
    assert r.allowed is True


def test_dotdot_cannot_escape_into_main():
    """P1: .. must not bypass guard_write into main."""
    r = guard_write(
        "C:/tmp/wt/../repo/secret.py",
        primary_main_path="C:/repo",
        under_lease_worktree="C:/tmp/wt",
    )
    # After canonicalize this is under main (or outside lease) — not allowed as lease write
    assert r.allowed is False


def test_case_change_still_main_on_windows():
    """P1: case flip of main path still blocked (Windows normcase)."""
    r = guard_write("c:/REPO/file.py", primary_main_path="C:/repo")
    assert r.allowed is False
    assert r.residual == "MAIN_IS_LEDGER"


def test_lease_nested_in_main_rejected():
    """P1: lease under main must not authorize writes inside main."""
    r = guard_write(
        "C:/repo/main/lease/x",
        primary_main_path="C:/repo/main",
        under_lease_worktree="C:/repo/main/lease",
    )
    assert r.allowed is False
    assert r.residual == "LEASE_NESTED_IN_MAIN"
