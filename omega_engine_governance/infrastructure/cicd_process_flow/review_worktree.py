"""Detached exact-head reviewer worktree lifecycle."""

from __future__ import annotations

import os
import subprocess
import tempfile
from pathlib import Path

from .review_contracts import CleanupResult, CleanupStatus, ReviewerWorktree, ReviewRefusal
from .review_git_runtime import run_git
from .review_repository import git_rev_parse, worktree_is_clean
from .review_runtime import _canonical_existing_path, _inside_root, _require_commit_oid


def materialize_head_worktree(
    repo_root: str | os.PathLike[str], pr_num: str, head_sha: str
) -> ReviewerWorktree:
    repository = _canonical_existing_path(repo_root, label="review repository")
    head_oid = _require_commit_oid(head_sha, field="headRefOid")
    exists = run_git(repository, "cat-file", "-e", f"{head_oid}^{{commit}}", check=False)
    if exists.returncode != 0:
        raise ReviewRefusal(
            "MISSING_HEAD_OBJECT", f"candidate {head_oid} is not local; reviewer never fetches"
        )
    temporary_root = Path(tempfile.mkdtemp(prefix=f"omega-review-pr-{pr_num}-worktree-"))
    worktree = temporary_root / "candidate"
    worktree_created = False
    try:
        temporary_root = _canonical_existing_path(temporary_root, label="reviewer worktree root")
        _validate_fresh_worktree_root(repository, temporary_root)
        _add_detached_worktree(repository, worktree, head_oid)
        worktree_created = True
        _verify_materialized_worktree(worktree, head_oid)
        return ReviewerWorktree(temporary_root, worktree, repository, head_oid)
    except Exception as error:
        cleanup_error = _cleanup_failed_materialization(
            repository, temporary_root, worktree, worktree_created
        )
        if cleanup_error is not None:
            raise ReviewRefusal("WORKTREE_SETUP_CLEANUP_FAILED", cleanup_error) from error
        raise


def _validate_fresh_worktree_root(repository: Path, temporary_root: Path) -> None:
    if _inside_root(repository, temporary_root):
        raise ReviewRefusal("INVALID_WORKTREE_ROOT", "reviewer worktree root must be external")
    if any(temporary_root.iterdir()):
        raise ReviewRefusal("FOREIGN_WORKTREE_ROOT", "new reviewer worktree root is not empty")


def _add_detached_worktree(repository: Path, worktree: Path, head_oid: str) -> None:
    added = run_git(
        repository, "worktree", "add", "--detach", str(worktree), head_oid, check=False
    )
    if added.returncode != 0 or not worktree.is_dir():
        raise ReviewRefusal(
            "WORKTREE_CREATE_FAILED",
            f"detached worktree creation failed: {(added.stderr or added.stdout)[:400]}",
        )


def _verify_materialized_worktree(worktree: Path, head_oid: str) -> None:
    actual = git_rev_parse(str(worktree), "HEAD^{commit}")
    clean, reason = worktree_is_clean(str(worktree))
    if actual != head_oid or not clean:
        raise ReviewRefusal(
            "WORKTREE_BINDING_FAILED", f"created worktree head={actual!r}, clean={clean}: {reason}"
        )


def _cleanup_failed_materialization(
    repository: Path, temporary_root: Path, worktree: Path, worktree_created: bool
) -> str | None:
    try:
        if worktree_created or worktree.exists():
            removed = run_git(repository, "worktree", "remove", str(worktree), check=False)
            if removed.returncode != 0 or worktree.exists():
                return (
                    "exact setup-failure worktree cleanup failed; "
                    f"retained={worktree}: {(removed.stderr or removed.stdout)[:400]}"
                )
        if temporary_root.exists() and not any(temporary_root.iterdir()):
            temporary_root.rmdir()
    except (OSError, ReviewRefusal, subprocess.SubprocessError) as cleanup_failure:
        return f"exact setup-failure cleanup raised; retained={worktree}: {cleanup_failure}"
    return None


def cleanup_reviewer_worktree(worktree: ReviewerWorktree) -> CleanupResult:
    try:
        removed = run_git(
            worktree.repository, "worktree", "remove", str(worktree.path), check=False
        )
        if removed.returncode != 0 or worktree.path.exists():
            raise ReviewRefusal(
                "WORKTREE_CLEANUP_FAILED",
                f"git worktree remove failed: {(removed.stderr or removed.stdout)[:400]}",
            )
        worktree.root.rmdir()
        return CleanupResult(
            CleanupStatus.SUCCEEDED,
            str(worktree.path),
            "reviewer worktree removed",
        )
    except Exception as error:  # noqa: BLE001 - cleanup must report host failures
        return CleanupResult(CleanupStatus.FAILED, str(worktree.path), str(error))
