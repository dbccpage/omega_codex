"""Exact-head and sole-merge-base locus verification."""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path

from .review_contracts import ReviewRefusal
from .review_git_runtime import run_git
from .review_repository import git_rev_parse, worktree_is_clean
from .review_runtime import _require_commit_oid


def observe_origin_main(repository: str | os.PathLike[str]) -> str:
    result = run_git(
        Path(repository), "rev-parse", "--verify",
        "refs/remotes/origin/main^{commit}", check=False,
    )
    if result.returncode != 0:
        raise ReviewRefusal(
            "MISSING_ORIGIN_MAIN", "refs/remotes/origin/main is missing or not a commit"
        )
    return _require_commit_oid(result.stdout.strip(), field="observed origin/main")


def assert_locus(
    wt_path: str,
    head_sha: str,
    *,
    base_sha: str | None = None,
    base_ref: str | None = None,
) -> dict:
    requested_head = _require_commit_oid(head_sha, field="headRefOid")
    if base_ref != "main":
        return _locus_setup_failure(
            requested_head, base_sha, base_ref,
            f"baseRefName must be 'main', got {base_ref!r}",
        )
    try:
        requested_main = _require_commit_oid(base_sha, field="baseRefOid")
        observation = _observe_locus(wt_path, requested_head, requested_main)
    except ReviewRefusal as error:
        return _locus_setup_failure(requested_head, base_sha, base_ref, str(error))
    failures = _locus_failures(observation, requested_head, requested_main)
    if failures:
        return _locus_payload(
            observation, requested_head, requested_main, base_ref, "; ".join(failures)
        )
    result = _locus_payload(observation, requested_head, requested_main, base_ref, "")
    result.update(
        {
            "name": "locus",
            "status": "PASS",
            "detail": (
                f"clean exact HEAD {requested_head[:12]}; exact origin/main "
                f"{requested_main[:12]} is sole merge base"
            ),
            "worktree_clean": True,
            "path": wt_path,
        }
    )
    return result


@dataclass(frozen=True, slots=True)
class _LocusObservation:
    actual_head: str | None
    observed_main: str
    clean: bool
    clean_detail: str
    head_object_ok: bool
    base_object_ok: bool
    ancestor_ok: bool
    merge_base_ok: bool
    merge_bases: tuple[str, ...]


def _observe_locus(
    wt_path: str, requested_head: str, requested_main: str
) -> _LocusObservation:
    repository = Path(wt_path)
    clean, clean_detail = worktree_is_clean(wt_path)
    head_object = run_git(
        repository, "cat-file", "-e", f"{requested_head}^{{commit}}", check=False
    )
    base_object = run_git(
        repository, "cat-file", "-e", f"{requested_main}^{{commit}}", check=False
    )
    ancestor = run_git(
        repository, "merge-base", "--is-ancestor", requested_main, requested_head, check=False
    )
    merge_base = run_git(
        repository, "merge-base", "--all", requested_main, requested_head, check=False
    )
    return _LocusObservation(
        git_rev_parse(wt_path, "HEAD^{commit}"),
        observe_origin_main(wt_path),
        clean,
        clean_detail,
        head_object.returncode == 0,
        base_object.returncode == 0,
        ancestor.returncode == 0,
        merge_base.returncode == 0,
        tuple(line for line in merge_base.stdout.splitlines() if line),
    )


def _locus_failures(
    observation: _LocusObservation, requested_head: str, requested_main: str
) -> list[str]:
    failures: list[str] = []
    if observation.actual_head != requested_head:
        failures.append(f"HEAD {observation.actual_head!r} != {requested_head!r}")
    if observation.observed_main != requested_main:
        failures.append(
            f"origin/main {observation.observed_main!r} != GitHub baseRefOid {requested_main!r}"
        )
    if not observation.clean:
        failures.append(observation.clean_detail)
    if not observation.head_object_ok or not observation.base_object_ok:
        failures.append("head or base does not resolve as a commit")
    if not observation.ancestor_ok:
        failures.append("expected main is not an ancestor of candidate head")
    if not observation.merge_base_ok or observation.merge_bases != (requested_main,):
        failures.append(f"sole merge base mismatch: {observation.merge_bases!r}")
    return failures


def _locus_setup_failure(
    requested_head: str, base_sha: str | None, base_ref: str | None, detail: str
) -> dict[str, object]:
    return {
        "name": "locus", "status": "FAIL", "detail": detail,
        "requested_sha": requested_head, "requested_base_sha": base_sha,
        "base_ref": base_ref,
    }


def _locus_payload(
    observation: _LocusObservation,
    requested_head: str,
    requested_main: str,
    base_ref: str | None,
    detail: str,
) -> dict[str, object]:
    return {
        "name": "locus", "status": "FAIL", "detail": detail,
        "inspected_sha": observation.actual_head, "requested_sha": requested_head,
        "requested_base_sha": requested_main,
        "observed_main_sha": observation.observed_main, "base_ref": base_ref,
        "merge_bases": list(observation.merge_bases),
        "worktree_clean": observation.clean,
    }
