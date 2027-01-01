from __future__ import annotations

from omega_engine_governance.domain.swarm_control.git_hygiene_policy import (
    check_command,
)


def test_broad_staging_fails():
    assert check_command("git add -A").ok is False
    assert check_command("git add .").residual == "BROAD_STAGING_FORBIDDEN"


def test_force_worktree_fails():
    r = check_command("git worktree remove --force C:/tmp/x")
    assert r.ok is False
    assert r.residual == "FORCE_WORKTREE_REMOVE_FORBIDDEN_DEFAULT"


def test_pathspec_passes():
    assert check_command("git add -- path/a.md").ok is True


def test_git_c_broad_staging_fails():
    """P1: git -C repo add -A must not bypass broad-staging policy."""
    r = check_command("git -C repo add -A")
    assert r.ok is False
    assert r.residual == "BROAD_STAGING_FORBIDDEN"
    r2 = check_command("git -C C:/tmp/wt add --all")
    assert r2.ok is False


def test_no_pager_broad_staging_fails():
    """P1: git --no-pager add -A must not bypass via regex."""
    r = check_command("git --no-pager add -A")
    assert r.ok is False
    assert r.residual == "BROAD_STAGING_FORBIDDEN"
    r2 = check_command(["git", "--no-pager", "-C", "repo", "add", "--all"])
    assert r2.ok is False
