#!/usr/bin/env python3
"""Authority-null exact-head PR review composition root and CLI."""

from __future__ import annotations

import argparse
import datetime
import json
import os
import sys
from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path

if __name__ == "__main__" and not __package__:
    print(
        "Use py -3.12 -m "
        "omega_engine_governance.infrastructure.cicd_process_flow.review_pr",
        file=sys.stderr,
    )
    raise SystemExit(2)

from omega_engine_operations.domain.cicd import TrustedEvaluatorAnchorV1
from omega_engine_operations.infrastructure.cicd import (
    local_ci_host as trusted_local_ci_host,
)

from .review_comment_delivery import comment_body, deliver_pr_comment
from .review_contracts import (
    _PASS_VERDICTS,
    PREFLIGHT_ACTOR,
    REQUIRED_CHECKS,
    CleanupResult,
    CleanupStatus,
    CommentDeliveryResult,
    CommentDeliveryStatus,
    LocalCiReviewRequest,
    ReviewerWorktree,
    ReviewRefusal,
)
from .review_delivery import PrMetadata, fetch_pr_metadata
from .review_git_runtime import run_git
from .review_local_ci import check_local_ci
from .review_locus import assert_locus, observe_origin_main
from .review_report_storage import (
    prepare_audit_report_directory,
    write_audit_reports,
)
from .review_repository import (
    parse_pr_number,
    validate_protected_anchors_before_materialization,
)
from .review_runbook import check_runbook_recipes
from .review_runtime import _canonical_existing_path, _require_commit_oid
from .review_worktree import cleanup_reviewer_worktree, materialize_head_worktree


def check_symbol_game_cochains(
    worktree_path: Path,
    *,
    base_sha: str | None,
    head_sha: str | None,
    pr_number: str,
    audit_dir: Path | None = None,
) -> dict[str, object]:
    """
    Evaluate the declared changed-Python carrier through the native functional port.
    This bounded projection does not certify whole-repository dependencies.
    """
    result: dict[str, object] = {
        "name": "symbol_game_cochain_audit",
        "status": "PASS",
        "detail": "Symbol Game cochain audit passed with exact coboundary",
        "terminal_status": "PASS_TO_MASTER",
        "rounds_completed": 1,
        "evidence_sha256": None,
        "uns_trace_path": None,
        "authority_effect": "None",
    }
    try:
        from omega_engine_operations.use_cases.symbol_game_runner.symbol_game_runner_use_case import (  # noqa: E501
            SymbolGameRunnerUseCase,
        )

        if not base_sha or not head_sha:
            raise ValueError("COCHAIN_REVISIONS_REQUIRED")
        diff_text = run_git(worktree_path, "diff", f"{base_sha}...{head_sha}").stdout
        paths = run_git(
            worktree_path, "diff", "--name-only", "--diff-filter=ACMR", "-z",
            f"{base_sha}...{head_sha}", "--", "*.py",
        ).stdout.split("\0")
        paths = list(filter(None, paths))
        if len(paths) > 256:
            raise ValueError("SOURCE_CARRIER_BUDGET_EXCEEDED")
        sources = {}
        source_bytes = 0
        for path in paths:
            module = path.removesuffix(".py").replace("/", ".").removesuffix(".__init__")
            if module in sources:
                raise ValueError(f"COCHAIN_MODULE_COLLISION: {module}")
            source = run_git(worktree_path, "show", f"{head_sha}:{path}").stdout
            source_bytes += len(source.encode("utf-8"))
            if source_bytes > 2_000_000:
                raise ValueError("SOURCE_CARRIER_BUDGET_EXCEEDED")
            sources[module] = source
        if not sources:
            result.update(
                status="PASS", terminal_status="NO_APPLICABLE_PYTHON_INPUTS",
                rounds_completed=0,
                detail="No added or modified Python sources; no cochain valuation claimed",
            )
            return result
        from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
        from omega_engine_operations.use_cases.cicd.host_tools import ensure_symbol_game_host
        from omega_engine_pfp.infrastructure.adapters.exact_rust_adapter import (
            RustExactEngineAdapter,
        )

        binary = ensure_symbol_game_host(worktree_path)
        if binary is None:
            raise ValueError("COCHAIN_NATIVE_HOST_UNAVAILABLE")
        runner = SymbolGameRunnerUseCase(
            target_dir=audit_dir,
            functional_port=RustExactEngineAdapter(host=RustSymbolGameHost(binary=binary)),
        )
        audit_res = runner.run_pr_diff_audit(
            diff_text=diff_text,
            pr_id=f"pr_{pr_number}",
            pr_title=f"PR #{pr_number} Cochain Audit",
            source_files=sources,
        )

        result.update(_cochain_success(audit_res))
    except Exception as error:  # noqa: BLE001 - gate boundary converts to residual
        result.update(
            {
                "status": "WARN",
                "detail": f"Symbol Game cochain audit non-blocking warning: {error}",
                "terminal_status": "OPEN_RESIDUAL",
            }
        )
    return result


def _cochain_success(audit: Mapping[str, object]) -> dict[str, object]:
    terminal_status = audit.get("terminal_status", "PASS_TO_MASTER")
    status = "PASS" if terminal_status in ("PASS_TO_MASTER", "EXACT_REPAIR") else "WARN"
    return {
        "status": status,
        "detail": f"Symbol Game cochain audit completed with status {terminal_status}",
        "terminal_status": terminal_status,
        "rounds_completed": audit.get("rounds_completed", 1),
        "evidence_sha256": audit.get("evidence_sha256"),
        "uns_trace_path": audit.get("uns_trace_path"),
        "scope": audit.get("scope"),
    }


def format_check_line(check: Mapping[str, object]) -> str:
    return f"- [{check['status']}] {check['name']}: {check.get('detail', '')}"


def aggregate_verdict(checks: Sequence[Mapping[str, object]]) -> tuple[str, bool]:
    required: dict[str, list[Mapping[str, object]]] = {
        name: [] for name in REQUIRED_CHECKS
    }
    for check in checks:
        name = check.get("name")
        if isinstance(name, str) and name in required:
            required[name].append(check)
    if any(len(required[name]) != 1 for name in REQUIRED_CHECKS):
        return "REFUSE_UNTIL_WITNESSED", False
    locus = required["locus"][0]
    local_ci = required["local_ci"][0]
    if locus.get("status") != "PASS" or local_ci.get("status") != "PASS":
        return "REFUSE_UNTIL_WITNESSED", False
    verdict = local_ci.get("verdict")
    if not isinstance(verdict, str) or verdict not in _PASS_VERDICTS:
        return "REFUSE_UNTIL_WITNESSED", False
    return verdict, True

@dataclass(slots=True)
class _AuditState:
    checks: list[dict[str, object]] = field(default_factory=list)
    metadata: PrMetadata | None = None
    worktree: ReviewerWorktree | None = None
    report_directory: Path | None = None
    cleanup: CleanupResult = field(
        default_factory=lambda: CleanupResult(
            CleanupStatus.SUCCEEDED, "", "no worktree created"
        )
    )
    operational_failures: list[str] = field(default_factory=list)


@dataclass(frozen=True, slots=True)
class _AuditRequest:
    repository: Path
    trusted_head: str
    trusted_baseline: tuple[TrustedEvaluatorAnchorV1, ...]
    pr_number: str
    output_dir: str | None
    post_comment: bool


def audit_pr(
    pr_input: str | int,
    *,
    trusted_repository: str | os.PathLike[str],
    trusted_head: str,
    output_dir: str | None = None,
    post_comment: bool = True,
) -> dict:
    pr_number = parse_pr_number(str(pr_input))
    repository = _canonical_existing_path(
        trusted_repository, label="trusted reviewer repository"
    )
    exact_trusted_head = _require_commit_oid(trusted_head, field="trusted_head")
    trusted_evaluator_baseline = (
        trusted_local_ci_host.derive_trusted_evaluator_baseline(
            repository,
            trusted_head=exact_trusted_head,
        )
    )
    request = _AuditRequest(
        repository,
        exact_trusted_head,
        trusted_evaluator_baseline,
        pr_number,
        output_dir,
        post_comment,
    )
    state = _AuditState()
    try:
        _collect_audit_checks(state, request)
    except Exception as error:  # noqa: BLE001 - audit boundary converts to residual
        _record_audit_failure(state, error)
    finally:
        _cleanup_audit_worktree(state)
    return _render_audit_result(state, request)


def _collect_audit_checks(
    state: _AuditState,
    request: _AuditRequest,
) -> None:
    state.metadata = fetch_pr_metadata(request.repository, request.pr_number)
    observed_main = observe_origin_main(request.repository)
    if observed_main != state.metadata.base_oid:
        raise ReviewRefusal(
            "GITHUB_BASE_OID_MISMATCH",
            f"GitHub base {state.metadata.base_oid} != local origin/main "
            f"{observed_main}",
        )
    validate_protected_anchors_before_materialization(
        request.repository,
        candidate_head=state.metadata.head_oid,
        trusted_baseline=request.trusted_baseline,
    )
    state.worktree = materialize_head_worktree(
        request.repository, request.pr_number, state.metadata.head_oid
    )
    state.report_directory = prepare_audit_report_directory(
        pr_number=request.pr_number,
        head_oid=state.metadata.head_oid,
        audited_worktree=state.worktree.path,
        output_dir=request.output_dir,
    )
    locus = assert_locus(
        str(state.worktree.path), state.metadata.head_oid,
        base_sha=state.metadata.base_oid, base_ref=state.metadata.base_ref_name,
    )
    state.checks.append(locus)
    if locus["status"] != "PASS":
        state.checks.append(_skipped_local_ci("exact locus refused"))
        return
    runbook = check_runbook_recipes(state.worktree.path)
    state.checks.append(runbook)
    if runbook["status"] != "PASS":
        state.checks.append(_skipped_local_ci("runbook recipe preflight refused"))
        return
    _append_local_ci_checks(state, request)


def _append_local_ci_checks(state: _AuditState, request: _AuditRequest) -> None:
    assert state.metadata is not None and state.worktree is not None
    local_ci = check_local_ci(LocalCiReviewRequest(
        repository=state.worktree.path, trusted_repository=request.repository,
        trusted_head=request.trusted_head, expected_head=state.metadata.head_oid,
        expected_main=state.metadata.base_oid,
    ))
    state.checks.append(local_ci)
    if isinstance(local_ci.get("operational_failure"), str):
        state.operational_failures.append(str(local_ci["operational_failure"]))
    if local_ci["status"] == "PASS":
        state.checks.append(check_symbol_game_cochains(
            state.worktree.path, base_sha=state.metadata.base_oid,
            head_sha=state.metadata.head_oid, pr_number=request.pr_number,
            audit_dir=state.report_directory,
        ))


def _skipped_local_ci(reason: str) -> dict[str, object]:
    return {
        "name": "local_ci", "status": "FAIL",
        "detail": f"not executed because {reason}", "verdict": None,
    }


def _record_audit_failure(state: _AuditState, error: Exception) -> None:
    names = {check.get("name") for check in state.checks}
    if "locus" not in names:
        state.checks.append({
            "name": "locus", "status": "FAIL", "detail": str(error),
            "inspected_sha": None,
            "requested_sha": state.metadata.head_oid if state.metadata else None,
        })
    if "local_ci" not in names:
        state.checks.append(_skipped_local_ci("locus setup refused"))


def _cleanup_audit_worktree(state: _AuditState) -> None:
    if state.worktree is None:
        return
    state.cleanup = cleanup_reviewer_worktree(state.worktree)
    if state.cleanup.status is CleanupStatus.FAILED:
        state.operational_failures.append(
            f"worktree cleanup failed; retained={state.cleanup.path}: {state.cleanup.detail}"
        )


def _render_audit_result(
    state: _AuditState, request: _AuditRequest
) -> dict[str, object]:
    outcome = _audit_outcome(state)
    payload = _audit_payload(state, request, outcome)
    comment_delivery = _deliver_audit_comment(state, request, outcome)
    payload["comment_delivery"] = asdict(comment_delivery)
    reports = _persist_audit_reports(state, request, outcome, payload)
    return _audit_response(state, request, outcome, comment_delivery, reports)


@dataclass(frozen=True, slots=True)
class _AuditOutcome:
    verdict: str
    checks_passed: bool
    report_lines: tuple[str, ...]
    inspected_head: object


@dataclass(frozen=True, slots=True)
class _AuditReports:
    markdown: Path | None = None
    jsonl: Path | None = None


def _audit_outcome(state: _AuditState) -> _AuditOutcome:
    verdict, checks_passed = aggregate_verdict(state.checks)
    inspected = next(
        (check.get("inspected_sha") for check in state.checks if check.get("name") == "locus"),
        None,
    )
    return _AuditOutcome(
        verdict,
        checks_passed,
        tuple(format_check_line(check) for check in state.checks),
        inspected,
    )


def _audit_payload(
    state: _AuditState, request: _AuditRequest, outcome: _AuditOutcome
) -> dict[str, object]:
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return {
        "timestamp_utc": now,
        "audit_id": f"omc_preflight_pr{request.pr_number}",
        "actor": PREFLIGHT_ACTOR,
        "identity_class": "local_ruleset_preflight",
        "not_connector_omc": True,
        "target": f"PR #{request.pr_number}",
        "branch": state.metadata.head_ref_name if state.metadata else None,
        "requested_head_sha": state.metadata.head_oid if state.metadata else None,
        "inspected_head_sha": outcome.inspected_head,
        "base_sha": state.metadata.base_oid if state.metadata else None,
        "trusted_repository": str(request.repository),
        "trusted_head": request.trusted_head,
        "verdict": outcome.verdict,
        "checks_passed": outcome.checks_passed,
        "checks": state.checks,
        "required_checks": list(REQUIRED_CHECKS),
        "authority_effect": None,
        "creates_execution_authority": False,
        "worktree_cleanup": asdict(state.cleanup),
        "operational_failures": state.operational_failures,
    }


def _deliver_audit_comment(
    state: _AuditState, request: _AuditRequest, outcome: _AuditOutcome
) -> CommentDeliveryResult:
    if not request.post_comment:
        return CommentDeliveryResult(
            CommentDeliveryStatus.NOT_REQUESTED, 0, "comment not requested"
        )
    cochain_check = next(
        (c for c in state.checks if c.get("name") == "symbol_game_cochain_audit"), None
    )
    return deliver_pr_comment(
        request.repository,
        pr_number=request.pr_number,
        body=comment_body(
            pr_number=request.pr_number,
            head_oid=state.metadata.head_oid if state.metadata else None,
            verdict=outcome.verdict,
            report_lines=outcome.report_lines,
            cochain_audit=cochain_check,
        ),
    )


def _persist_audit_reports(
    state: _AuditState,
    request: _AuditRequest,
    outcome: _AuditOutcome,
    payload: dict[str, object],
) -> _AuditReports:
    if state.report_directory is None:
        return _AuditReports()
    try:
        markdown, jsonl = write_audit_reports(
            state.report_directory,
            pr_number=request.pr_number,
            payload=payload,
            report_lines=outcome.report_lines,
        )
        return _AuditReports(markdown, jsonl)
    except (OSError, ReviewRefusal) as error:
        state.operational_failures.append(f"audit report write failed: {error}")
        return _AuditReports()


def _audit_exit_eligible(
    state: _AuditState,
    outcome: _AuditOutcome,
    delivery: CommentDeliveryResult,
    reports: _AuditReports,
) -> bool:
    comment_ok = delivery.status in {
        CommentDeliveryStatus.NOT_REQUESTED,
        CommentDeliveryStatus.SUCCEEDED,
    }
    return (
        outcome.checks_passed
        and state.cleanup.status is CleanupStatus.SUCCEEDED
        and not state.operational_failures
        and reports.markdown is not None
        and comment_ok
    )


def _audit_response(
    state: _AuditState,
    request: _AuditRequest,
    outcome: _AuditOutcome,
    delivery: CommentDeliveryResult,
    reports: _AuditReports,
) -> dict[str, object]:
    exit_eligible = _audit_exit_eligible(state, outcome, delivery, reports)
    return {
        "pr_number": request.pr_number,
        "verdict": outcome.verdict,
        "requested_head_sha": state.metadata.head_oid if state.metadata else None,
        "inspected_head_sha": outcome.inspected_head,
        "base_sha": state.metadata.base_oid if state.metadata else None,
        "pr_url": state.metadata.url if state.metadata else None,
        "comment_url": delivery.url,
        "comment_delivery": asdict(delivery),
        "report_md": str(reports.markdown) if reports.markdown else None,
        "report_jsonl": str(reports.jsonl) if reports.jsonl else None,
        "checks": state.checks,
        "worktree_cleanup": asdict(state.cleanup),
        "operational_failures": state.operational_failures,
        "authority_effect": None,
        "creates_execution_authority": False,
        "exit_eligible": exit_eligible,
        "exit_code": 0 if exit_eligible else 1,
    }


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="review_pr")
    parser.add_argument("pr")
    parser.add_argument("--trusted-repository", type=Path, required=True)
    parser.add_argument("--trusted-head", required=True)
    parser.add_argument("--output-dir")
    parser.add_argument("--no-comment", action="store_true")
    parser.add_argument("--json", action="store_true", help="Emit the audit result as JSON")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    arguments = _parser().parse_args(argv)
    try:
        result = audit_pr(
            arguments.pr,
            trusted_repository=arguments.trusted_repository,
            trusted_head=arguments.trusted_head,
            output_dir=arguments.output_dir,
            post_comment=not arguments.no_comment,
        )
    except (OSError, ReviewRefusal, ValueError) as error:
        if arguments.json:
            print(json.dumps({
                "verdict": "REFUSE_UNTIL_WITNESSED", "exit_code": 1,
                "operational_failures": [str(error)],
            }))
        else:
            print(f"review_pr: REFUSED: {error}", file=sys.stderr)
        return 1
    if arguments.json:
        print(json.dumps(result))
    else:
        print(f"PR #{result['pr_number']} preflight: {result['verdict']}")
        if result.get("comment_url"):
            print(f"Comment URL: {result['comment_url']}")
    return int(result["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
