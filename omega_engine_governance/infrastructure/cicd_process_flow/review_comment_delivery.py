"""Authority-null GitHub comment delivery adapter."""

from __future__ import annotations

import time
from collections.abc import Mapping, Sequence
from pathlib import Path

from .review_contracts import (
    COMMENT_TIMEOUT_SECONDS,
    EXPECTED_GITHUB_REPOSITORY,
    BoundedProcessResult,
    CommentDeliveryResult,
    CommentDeliveryStatus,
)
from .review_environment import github_environment
from .review_process import BoundedProcessRequest, run_bounded_process
from .review_runtime import _resolve_host_executable


def deliver_pr_comment(
    repository: Path,
    *,
    pr_number: str,
    body: str,
    env: Mapping[str, str] | None = None,
) -> CommentDeliveryResult:
    try:
        gh = _resolve_host_executable(
            "gh", repository=repository, search_path=True, label="gh"
        )
        result = run_bounded_process(
            BoundedProcessRequest(
                command=(
                    str(gh), "pr", "comment", pr_number, "--repo",
                    EXPECTED_GITHUB_REPOSITORY, "--body", body,
                ),
                cwd=repository,
                env=github_environment(env),
                deadline=time.monotonic() + COMMENT_TIMEOUT_SECONDS,
            )
        )
    except Exception as error:  # noqa: BLE001 - delivery boundary converts to residual
        return CommentDeliveryResult(CommentDeliveryStatus.FAILED, 1, str(error))
    return interpret_comment_result(result, pr_number=pr_number)


def interpret_comment_result(
    result: BoundedProcessResult, *, pr_number: str
) -> CommentDeliveryResult:
    if result.timed_out or result.overflow_stream:
        return CommentDeliveryResult(
            CommentDeliveryStatus.AMBIGUOUS,
            1,
            "comment outcome uncertain after timeout or output overflow",
        )
    if result.returncode != 0:
        return CommentDeliveryResult(
            CommentDeliveryStatus.FAILED,
            1,
            f"gh pr comment exited {result.returncode}: {result.stderr[:400]}",
        )
    urls = [
        line.strip()
        for line in result.stdout.splitlines()
        if line.strip().startswith(
            f"https://github.com/{EXPECTED_GITHUB_REPOSITORY}/pull/{pr_number}#issuecomment-"
        )
    ]
    if len(urls) != 1:
        return CommentDeliveryResult(
            CommentDeliveryStatus.AMBIGUOUS,
            1,
            f"comment command returned {len(urls)} direct URLs",
        )
    return CommentDeliveryResult(
        CommentDeliveryStatus.SUCCEEDED, 1, "comment observed", urls[0]
    )


def comment_body(
    *,
    pr_number: str,
    head_oid: str | None,
    verdict: str,
    report_lines: Sequence[str],
    cochain_audit: Mapping[str, object] | None = None,
) -> str:
    cochain_section = ""
    if cochain_audit:
        cochain_section = f"""
### Symbol Game Cochain Audit
- **Status:** `{cochain_audit.get("status")}`
- **Terminal Verdict:** `{cochain_audit.get("terminal_status")}`
- **Evidence Digest:** `{cochain_audit.get("evidence_sha256")}`
- **UNS Trace:** `{cochain_audit.get("uns_trace_path")}`
"""
    typed_checks = "\n".join(report_lines)
    return f"""## Local Ruleset Preflight (PR #{pr_number})

- **Audit runner:** `omega_engine_governance/infrastructure/cicd_process_flow/review_pr.py`
- **Requested head:** `{head_oid}`
- **Verdict:** `{verdict}`
- **AuthorityEffect:** `None`
- **Creates execution authority:** `false`

### Typed checks

{typed_checks}
{cochain_section}
This comment is authority-null diagnostic evidence and grants no execution or landing authority.
"""
