from __future__ import annotations

import hashlib
import json
import os
import sys
import time
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_comment_delivery as comment_delivery,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_contracts as contracts,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_delivery as delivery,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_environment as review_environment,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_git_runtime as git_runtime,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_local_ci as local_ci_review,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_local_ci_invocation as local_ci_invocation,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_local_ci_phases as local_ci_phases,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_local_ci_receipt as local_ci_receipt,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_pr as review,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_process as process_runtime,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_report_storage as report_storage,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_repository as repository_review,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_runbook as runbook_review,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_runtime as runtime,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_trusted_runtime as trusted_runtime,
)
from omega_engine_governance.infrastructure.cicd_process_flow import (
    review_worktree as worktree_review,
)
from omega_engine_operations.domain import cicd as protocol

HEAD = "a" * 40
MAIN = "b" * 40
OTHER = "c" * 40
RESULTS_DIGEST = "d" * 64
TRUSTED_HEAD = "e" * 40


def _make_repository(tmp_path: Path) -> Path:
    repository = tmp_path / "repository"
    runner = (
        repository / "omega_engine_operations" / "entrypoints" / "local_ci.py"
    )
    runner.parent.mkdir(parents=True)
    runner.write_text("# canonical test runner\n", encoding="utf-8")
    return repository


def _request(
    repository: Path,
    *,
    trusted_repository: Path | None = None,
    timeout_seconds: float = contracts.LOCAL_CI_REVIEW_TIMEOUT_SECONDS,
) -> contracts.LocalCiReviewRequest:
    return contracts.LocalCiReviewRequest(
        repository=repository,
        trusted_repository=trusted_repository or repository.parent / "trusted",
        trusted_head=TRUSTED_HEAD,
        expected_head=HEAD,
        expected_main=MAIN,
        timeout_seconds=timeout_seconds,
    )


def _process(
    returncode: int = 0,
    *,
    stdout: str = "",
    stderr: str = "",
    timed_out: bool = False,
    overflow_stream: str | None = None,
    termination_attempted: bool = False,
) -> contracts.BoundedProcessResult:
    return contracts.BoundedProcessResult(
        returncode,
        stdout,
        stderr,
        timed_out,
        overflow_stream,
        termination_attempted,
    )


def _install_check_harness(
    monkeypatch: pytest.MonkeyPatch,
    repository: Path,
    *,
    verdict: protocol.LocalCiVerdict = protocol.LocalCiVerdict.PREFLIGHT_PASS,
    cli_result: contracts.BoundedProcessResult | None = None,
    verifier_result: contracts.BoundedProcessResult | None = None,
    write_receipt: bool = True,
    receipt_digest: str = RESULTS_DIGEST,
    receipt_bytes: bytes = b"{}",
) -> list[tuple[tuple[str, ...], dict[str, object]]]:
    calls: list[tuple[tuple[str, ...], dict[str, object]]] = []
    trusted_repository = repository.parent / "trusted"
    canonical_runner = (
        trusted_repository
        / "omega_engine_operations"
        / "entrypoints"
        / "local_ci.py"
    )
    canonical_runner.parent.mkdir(parents=True, exist_ok=True)
    canonical_runner.write_text("# trusted test runner\n", encoding="utf-8")
    trusted_protocol = canonical_runner.with_name("local_ci_receipt_verifier.py")
    trusted_protocol.write_text("# trusted test protocol\n", encoding="utf-8")
    trusted_host = (
        trusted_repository
        / "omega_engine_operations"
        / "infrastructure"
        / "cicd"
        / "local_ci_host.py"
    )
    trusted_host.parent.mkdir(parents=True, exist_ok=True)
    trusted_host.write_text("# trusted host use case\n", encoding="utf-8")
    trusted_review = (
        trusted_repository
        / "omega_engine_governance"
        / "infrastructure"
        / "cicd_process_flow"
        / "review_runtime.py"
    )
    trusted_review.parent.mkdir(parents=True, exist_ok=True)
    trusted_review.write_text("# trusted test reviewer\n", encoding="utf-8")
    monkeypatch.setattr(
        local_ci_invocation,
        "resolve_pinned_interpreter",
        lambda _repository: Path(sys.executable),
    )
    fake_receipt = SimpleNamespace(
        verdict=verdict,
        results_sha256=receipt_digest,
        observed_head_before=HEAD,
        observed_head_after=HEAD,
        observed_main_before=MAIN,
        observed_main_after=MAIN,
        candidate_manifest=SimpleNamespace(),
        evaluator_anchors=(),
    )
    monkeypatch.setattr(
        local_ci_phases, "parse_local_ci_receipt_bytes", lambda _data: fake_receipt
    )
    monkeypatch.setattr(
        local_ci_phases.protocol,
        "LocalCiVerificationInputsV1",
        lambda **values: SimpleNamespace(**values),
    )
    trusted_context = contracts.TrustedVerifierContext(
        repository=trusted_repository,
        head_oid=TRUSTED_HEAD,
        review_module=trusted_review,
        protocol_module=trusted_protocol,
        host_module=trusted_host,
        evaluator_baseline=(),
    )
    monkeypatch.setattr(
        local_ci_invocation,
        "resolve_trusted_verifier_context",
        lambda *_args, **_kwargs: trusted_context,
    )
    monkeypatch.setattr(
        local_ci_review,
        "resolve_trusted_verifier_context",
        lambda *_args, **_kwargs: trusted_context,
    )
    monkeypatch.setattr(
        local_ci_invocation, "resolve_local_ci_runner", lambda _repo: canonical_runner
    )
    monkeypatch.setattr(
        local_ci_review.trusted_local_ci_host,
        "validate_candidate_evaluator_anchors",
        lambda *_args, **_kwargs: (),
    )
    monkeypatch.setattr(
        local_ci_review.trusted_local_ci_host,
        "observe_local_ci_verification_inputs",
        lambda *_args, **_kwargs: SimpleNamespace(evaluator_anchors=()),
    )
    monkeypatch.setattr(
        local_ci_phases,
        "verify_local_ci_receipt",
        lambda receipt, **_kwargs: receipt,
    )
    monkeypatch.setattr(
        local_ci_review,
        "receipt_summary",
        lambda _receipt: {
            "expected_head": HEAD,
            "observed_head_before": HEAD,
            "observed_head_after": HEAD,
            "expected_main": MAIN,
            "observed_main_before": MAIN,
            "observed_main_after": MAIN,
            "results_sha256": receipt_digest,
            "verdict": verdict.value,
        },
    )

    def fake_run(
        request: process_runtime.BoundedProcessRequest, **kwargs: object
    ) -> contracts.BoundedProcessResult:
        exact = tuple(str(item) for item in request.command)
        calls.append((exact, {
            "cwd": request.cwd,
            "env": request.env,
            "deadline": request.deadline,
            "max_capture_bytes": request.max_capture_bytes,
            **kwargs,
        }))
        if (
            len(exact) > 3
            and exact[1:4]
            == (
                "-B",
                "-m",
                "omega_engine_operations.entrypoints.local_ci",
            )
        ):
            if write_receipt:
                report = Path(exact[exact.index("--report-file") + 1])
                report.write_bytes(receipt_bytes)
            return cli_result or _process(
                stdout=f"OMEGA_LOCAL_CI_RESULTS_SHA256={RESULTS_DIGEST}\n"
            )
        if verifier_result is not None:
            return verifier_result
        receipt_path = Path(exact[exact.index("--receipt-file") + 1])
        receipt_sha256 = hashlib.sha256(receipt_path.read_bytes()).hexdigest()
        return _process(stdout=f"OMEGA_LOCAL_CI_RECEIPT_SHA256={receipt_sha256}\n")

    monkeypatch.setattr(local_ci_phases, "run_bounded_process", fake_run)
    return calls


def _check(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    **harness_options: object,
) -> tuple[dict, list[tuple[tuple[str, ...], dict[str, object]]], Path]:
    repository = _make_repository(tmp_path)
    calls = _install_check_harness(
        monkeypatch,
        repository,
        **harness_options,  # type: ignore[arg-type]
    )
    result = local_ci_review.check_local_ci(
        _request(repository),
        env={"PATH": os.environ.get("PATH", "")},
    )
    return result, calls, repository


def _metadata(*, head: str = HEAD, base: str = MAIN) -> delivery.PrMetadata:
    return delivery.PrMetadata(
        number="9",
        title="candidate",
        head_ref_name="codex/candidate",
        head_oid=head,
        base_ref_name="main",
        base_oid=base,
        url=f"https://github.com/{contracts.EXPECTED_GITHUB_REPOSITORY}/pull/9",
    )


def _install_audit_harness(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    *,
    local_verdict: str = protocol.LocalCiVerdict.PREFLIGHT_PASS.value,
    local_status: str = "PASS",
    locus_status: str = "PASS",
    cleanup: contracts.CleanupResult | None = None,
    comment: contracts.CommentDeliveryResult | None = None,
    local_operational_failure: str | None = None,
) -> tuple[dict, dict[str, int], Path, Path]:
    repository = tmp_path / "control-repository"
    repository.mkdir(parents=True)
    worktree_root = tmp_path / "owned-worktree"
    worktree = worktree_root / "candidate"
    worktree.mkdir(parents=True)
    report_directory = tmp_path / "retained-report"
    report_directory.mkdir()
    lease = contracts.ReviewerWorktree(worktree_root, worktree, repository, HEAD)
    counts = {"cleanup": 0, "comment": 0}

    monkeypatch.setattr(
        local_ci_review.trusted_local_ci_host,
        "derive_trusted_evaluator_baseline",
        lambda *_args, **_kwargs: (),
    )
    monkeypatch.setattr(review, "fetch_pr_metadata", lambda _repo, _number: _metadata())
    monkeypatch.setattr(review, "observe_origin_main", lambda _repo: MAIN)
    monkeypatch.setattr(
        review,
        "validate_protected_anchors_before_materialization",
        lambda *_args, **_kwargs: None,
    )
    monkeypatch.setattr(
        review, "materialize_head_worktree", lambda _repo, _number, _head: lease
    )
    monkeypatch.setattr(
        review,
        "prepare_audit_report_directory",
        lambda **_kwargs: report_directory,
    )
    monkeypatch.setattr(
        review,
        "assert_locus",
        lambda *_args, **_kwargs: {
            "name": "locus",
            "status": locus_status,
            "detail": "exact" if locus_status == "PASS" else "HEAD mismatch",
            "inspected_sha": HEAD if locus_status == "PASS" else OTHER,
        },
    )
    local_check = {
        "name": "local_ci",
        "status": local_status,
        "detail": "verified",
        "verdict": local_verdict,
        "authority_effect": None,
        "creates_execution_authority": False,
    }
    if local_operational_failure is not None:
        local_check["operational_failure"] = local_operational_failure
    monkeypatch.setattr(
        review,
        "check_local_ci",
        lambda *_args, **_kwargs: dict(local_check),
    )

    cleanup_result = cleanup or contracts.CleanupResult(
        contracts.CleanupStatus.SUCCEEDED, str(worktree), "removed"
    )

    def fake_cleanup(_lease: contracts.ReviewerWorktree) -> contracts.CleanupResult:
        counts["cleanup"] += 1
        return cleanup_result

    monkeypatch.setattr(review, "cleanup_reviewer_worktree", fake_cleanup)
    comment_result = comment or contracts.CommentDeliveryResult(
        contracts.CommentDeliveryStatus.NOT_REQUESTED, 0, "not requested"
    )

    def fake_comment(*_args: object, **_kwargs: object) -> contracts.CommentDeliveryResult:
        counts["comment"] += 1
        return comment_result

    monkeypatch.setattr(review, "deliver_pr_comment", fake_comment)
    result = review.audit_pr(
        "9",
        trusted_repository=repository,
        trusted_head=TRUSTED_HEAD,
        output_dir=str(report_directory),
        post_comment=False,
    )
    return result, counts, repository, worktree


def test_check_local_ci_uses_only_canonical_entrypoint(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    candidate = _make_repository(tmp_path)
    trusted_repository = tmp_path / "trusted"
    old = trusted_repository / "scripts" / "local_ci.py"
    old.parent.mkdir(parents=True)
    old.write_text("# stale\n", encoding="utf-8")
    with pytest.raises(contracts.ReviewRefusal, match="canonical local_ci.py"):
        runtime.resolve_local_ci_runner(trusted_repository)
    _install_check_harness(monkeypatch, candidate)
    canonical = trusted_repository / "omega_engine_operations" / "entrypoints" / "local_ci.py"
    invocation = local_ci_invocation.create_local_ci_invocation(
        _request(candidate, trusted_repository=trusted_repository)
    )
    try:
        assert invocation.runner == canonical
        assert invocation.command[:4] == (
            sys.executable,
            "-B",
            "-m",
            "omega_engine_operations.entrypoints.local_ci",
        )
        repository_index = invocation.command.index("--repository")
        assert Path(invocation.command[repository_index + 1]) == candidate
    finally:
        assert (
            local_ci_invocation.cleanup_owned_directory(invocation.temporary_directory).status
            is contracts.CleanupStatus.SUCCEEDED
        )


def test_check_local_ci_sanitizes_bypass_environment() -> None:
    environment = review_environment.sanitize_local_ci_env(
        {
            "Path": "host-path",
            "OMEGA_SKIP_CONTRACTS": "1",
            "omega_dual_home_allow_bootstrap": "1",
            "PYTHONPATH": "candidate",
            "pytest_addopts": "-p attacker",
            "GIT_OBJECT_DIRECTORY": "attacker-object-store",
        }
    )
    assert environment["Path"] == "host-path"
    assert environment["GIT_OBJECT_DIRECTORY"] == "attacker-object-store"
    assert not any(key.upper().startswith("OMEGA_SKIP_") for key in environment)
    assert "PYTHONPATH" not in {key.upper() for key in environment}
    assert environment["PYTEST_DISABLE_PLUGIN_AUTOLOAD"] == "1"


def test_check_local_ci_uses_fresh_nonce_exact_heads_and_reviewer_owned_temporary_directory(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    first, _, repository = _check(monkeypatch, tmp_path / "one")
    second, _, _ = _check(monkeypatch, tmp_path / "two")
    assert first["status"] == "PASS"
    assert first["nonce"] != second["nonce"]
    assert len(first["nonce"]) == 64
    assert first["expected_head"] == HEAD and first["expected_main"] == MAIN
    receipt_file = Path(first["receipt_file"])
    assert not runtime._inside_root(repository, receipt_file)
    assert not receipt_file.parent.exists()


def test_check_local_ci_refuses_exit_zero_without_current_report(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _ = _check(monkeypatch, tmp_path, write_receipt=False)
    assert result["status"] == "FAIL"
    assert "fresh nonce-scoped receipt" in result["detail"]


def _assert_verifier_refusal(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, label: str
) -> dict[str, Any]:
    result, _, _ = _check(
        monkeypatch,
        tmp_path,
        verifier_result=_process(2, stderr=f"REFUSED: {label}"),
    )
    assert result["status"] == "FAIL"
    assert label in result["detail"]
    return result


def test_check_local_ci_refuses_empty_results(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    assert _assert_verifier_refusal(monkeypatch, tmp_path, "empty results")["status"] == "FAIL"


def test_check_local_ci_refuses_duplicate_results(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    assert _assert_verifier_refusal(monkeypatch, tmp_path, "duplicate results")["status"] == "FAIL"


def test_check_local_ci_refuses_unknown_result(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    assert _assert_verifier_refusal(monkeypatch, tmp_path, "unknown result")["status"] == "FAIL"


def test_check_local_ci_refuses_wrong_head(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    assert _assert_verifier_refusal(monkeypatch, tmp_path, "wrong head")["status"] == "FAIL"


def test_check_local_ci_refuses_wrong_expected_main(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    assert _assert_verifier_refusal(monkeypatch, tmp_path, "wrong expected main")["status"] == "FAIL"


def test_check_local_ci_refuses_wrong_nonce(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    assert _assert_verifier_refusal(monkeypatch, tmp_path, "wrong nonce")["status"] == "FAIL"


def test_check_local_ci_refuses_stale_fallback(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = _make_repository(tmp_path)
    stale = repository / "omega_engine_operations" / "cicd" / "evidence"
    stale.mkdir(parents=True)
    (stale / "local_ci_report.json").write_text("{}", encoding="utf-8")
    _install_check_harness(monkeypatch, repository, write_receipt=False)
    result = local_ci_review.check_local_ci(_request(repository))
    assert result["status"] == "FAIL"
    assert "fresh nonce-scoped receipt" in result["detail"]


def test_check_local_ci_refuses_anchor_substitution(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    assert _assert_verifier_refusal(monkeypatch, tmp_path, "anchor substitution")["status"] == "FAIL"


def test_check_local_ci_refuses_report_write_failure(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _ = _check(
        monkeypatch,
        tmp_path,
        cli_result=_process(2, stderr="atomic report write failed"),
        write_receipt=False,
    )
    assert result["status"] == "FAIL"
    assert "atomic report write failed" in result["detail"]


def test_check_local_ci_refuses_nonzero_exit_with_matching_receipt(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, calls, _ = _check(
        monkeypatch,
        tmp_path,
        cli_result=_process(
            1, stdout=f"OMEGA_LOCAL_CI_RESULTS_SHA256={RESULTS_DIGEST}\n"
        ),
    )
    assert result["status"] == "FAIL"
    assert len(calls) == 1


def test_check_local_ci_has_bounded_timeout(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, calls, _ = _check(
        monkeypatch,
        tmp_path,
        cli_result=_process(-1, timed_out=True, termination_attempted=True),
    )
    assert result["status"] == "FAIL"
    assert calls[0][1]["deadline"] > 0
    assert "deadline" in result["detail"]


def test_check_local_ci_rejects_bool_timeout_alias(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = _make_repository(tmp_path)
    spawned = False

    def forbidden(*_args: object, **_kwargs: object) -> object:
        nonlocal spawned
        spawned = True
        raise AssertionError("bool timeout reached child spawn")

    monkeypatch.setattr(local_ci_phases, "run_bounded_process", forbidden)
    result = local_ci_review.check_local_ci(
        _request(repository, trusted_repository=tmp_path / "trusted", timeout_seconds=True)
    )
    assert result["status"] == "FAIL"
    assert "timeout must be in" in result["detail"]
    assert spawned is False


def test_check_local_ci_receipt_separates_expected_main_before_and_after(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _ = _check(monkeypatch, tmp_path)
    receipt = result["receipt"]
    assert receipt["expected_main"] == MAIN
    assert receipt["observed_main_before"] == MAIN
    assert receipt["observed_main_after"] == MAIN


def test_check_local_ci_refuses_missing_stdout_results_sha256(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _ = _check(monkeypatch, tmp_path, cli_result=_process(stdout="ok\n"))
    assert result["status"] == "FAIL"


def test_check_local_ci_refuses_duplicate_stdout_results_sha256(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    line = f"OMEGA_LOCAL_CI_RESULTS_SHA256={RESULTS_DIGEST}\n"
    result, _, _ = _check(
        monkeypatch, tmp_path, cli_result=_process(stdout=line + line)
    )
    assert result["status"] == "FAIL"


def test_check_local_ci_refuses_malformed_stdout_results_sha256(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _ = _check(
        monkeypatch,
        tmp_path,
        cli_result=_process(
            stdout=f"prefix OMEGA_LOCAL_CI_RESULTS_SHA256={RESULTS_DIGEST}\n"
        ),
    )
    assert result["status"] == "FAIL"


def test_check_local_ci_refuses_nonzero_exit_with_matching_results_sha256(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, calls, _ = _check(
        monkeypatch,
        tmp_path,
        cli_result=_process(
            7, stdout=f"OMEGA_LOCAL_CI_RESULTS_SHA256={RESULTS_DIGEST}\n"
        ),
    )
    assert result["status"] == "FAIL" and len(calls) == 1


def test_check_local_ci_refuses_receipt_results_sha256_substitution(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _ = _check(monkeypatch, tmp_path, receipt_digest="e" * 64)
    assert result["status"] == "FAIL"
    assert "differs from external" in result["detail"]


def test_review_pr_required_checks_are_exactly_locus_and_local_ci() -> None:
    assert contracts.REQUIRED_CHECKS == ("locus", "local_ci")


def test_legacy_cargo_fence_and_operad_helpers_are_not_executed_or_required(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    def explode(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("legacy helper was dispatched")

    result, _, _, _ = _install_audit_harness(monkeypatch, tmp_path)
    assert result["exit_code"] == 0
    verdict, passed = review.aggregate_verdict(
        [
            {"name": "locus", "status": "PASS"},
            {
                "name": "local_ci",
                "status": "PASS",
                "verdict": protocol.LocalCiVerdict.PREFLIGHT_PASS.value,
            },
            {"name": "cargo", "status": "FAIL"},
        ]
    )
    assert passed and verdict == protocol.LocalCiVerdict.PREFLIGHT_PASS.value


def test_advisory_findings_verdict_remains_qualified_and_cli_exits_zero(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    qualified = protocol.LocalCiVerdict.PREFLIGHT_PASS_WITH_ADVISORY_FINDINGS.value
    result, _, _, _ = _install_audit_harness(
        monkeypatch, tmp_path, local_verdict=qualified
    )
    assert result["verdict"] == qualified and result["exit_code"] == 0
    monkeypatch.setattr(review, "audit_pr", lambda *_args, **_kwargs: result)
    assert (
        review.main(
            [
                "9",
                "--trusted-repository",
                str(tmp_path / "control-repository"),
                "--trusted-head",
                TRUSTED_HEAD,
                "--no-comment",
            ]
        )
        == 0
    )


def test_default_audit_output_is_external_and_does_not_dirty_locus(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    worktree = tmp_path / "candidate"
    worktree.mkdir()
    marker = worktree / "tracked.txt"
    marker.write_text("unchanged\n", encoding="utf-8")
    retained_root = tmp_path / "external" / "reports"
    monkeypatch.setattr(report_storage, "DEFAULT_RETAINED_AUDIT_ROOT", retained_root)
    directory = report_storage.prepare_audit_report_directory(
        pr_number="9", head_oid=HEAD, audited_worktree=worktree, output_dir=None
    )
    assert not runtime._inside_root(worktree, directory)
    assert tuple(worktree.iterdir()) == (marker,)


def test_explicit_output_dir_inside_locus_refuses(tmp_path: Path) -> None:
    worktree = tmp_path / "candidate"
    worktree.mkdir()
    refused_output = worktree / "audit"
    with pytest.raises(contracts.ReviewRefusal, match="inside candidate locus"):
        report_storage.prepare_audit_report_directory(
            pr_number="9",
            head_oid=HEAD,
            audited_worktree=worktree,
            output_dir=refused_output,
        )
    assert not refused_output.exists()


def test_explicit_output_dir_symlink_or_reparse_component_refuses(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    worktree = tmp_path / "candidate"
    worktree.mkdir()
    output = tmp_path / "external"
    output.mkdir()
    original = runtime._path_has_reparse_attribute
    monkeypatch.setattr(
        runtime,
        "_path_has_reparse_attribute",
        lambda path: runtime._same_path(path, output) or original(path),
    )
    with pytest.raises(contracts.ReviewRefusal, match="reparse"):
        report_storage.prepare_audit_report_directory(
            pr_number="9",
            head_oid=HEAD,
            audited_worktree=worktree,
            output_dir=output,
        )


def test_github_head_oid_mismatch_refuses(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _, _ = _install_audit_harness(monkeypatch, tmp_path, locus_status="FAIL")
    assert result["verdict"] == "REFUSE_UNTIL_WITNESSED"
    assert result["exit_code"] == 1


def test_failed_local_ci_skips_supplemental_cochain_audit(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _, _ = _install_audit_harness(
        monkeypatch, tmp_path, local_status="FAIL"
    )
    assert result["exit_code"] == 1
    assert "symbol_game_cochain_audit" not in {
        check["name"] for check in result["checks"]
    }


def test_github_base_ref_or_base_oid_mismatch_refuses(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    payload = {
        "number": 9,
        "title": "candidate",
        "headRefName": "branch",
        "headRefOid": HEAD,
        "baseRefName": "develop",
        "baseRefOid": MAIN,
        "url": f"https://github.com/{contracts.EXPECTED_GITHUB_REPOSITORY}/pull/9",
    }
    with pytest.raises(contracts.ReviewRefusal, match="baseRefName"):
        delivery.validate_pr_metadata(payload, requested_number="9")

    repository = tmp_path / "repository"
    repository.mkdir()
    monkeypatch.setattr(review, "fetch_pr_metadata", lambda *_args: _metadata())
    monkeypatch.setattr(review, "observe_origin_main", lambda _repo: OTHER)
    monkeypatch.setattr(
        local_ci_review.trusted_local_ci_host,
        "derive_trusted_evaluator_baseline",
        lambda *_args, **_kwargs: (),
    )
    monkeypatch.setattr(
        review,
        "materialize_head_worktree",
        lambda *_args: pytest.fail("base mismatch must refuse before materialization"),
    )
    result = review.audit_pr(
        "9",
        trusted_repository=repository,
        trusted_head=TRUSTED_HEAD,
        post_comment=False,
    )
    assert result["exit_code"] == 1
    assert "local origin/main" in result["checks"][0]["detail"]


@pytest.mark.parametrize("url", [
    "https://github.com/dbccpage/the_symbol_game/pull/9",
    "https://github.com/dbccpage/anomalonpy/pull/9",
    "https://github.com/attacker/anomalon/pull/9",
    "https://github.com/dbccpage/anomalon/pull/10",
    "https://evil.example/dbccpage/anomalon/pull/9",
])
def test_github_repository_url_mismatch_refuses(url: str) -> None:
    payload = {
        "number": 9,
        "title": "candidate",
        "headRefName": "branch",
        "headRefOid": HEAD,
        "baseRefName": "main",
        "baseRefOid": MAIN,
        "url": url,
    }

    with pytest.raises(contracts.ReviewRefusal, match="GITHUB_REPOSITORY_MISMATCH"):
        delivery.validate_pr_metadata(payload, requested_number="9")


def test_audit_reports_protected_paths_before_worktree_materialization(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    monkeypatch.setattr(
        local_ci_review.trusted_local_ci_host,
        "derive_trusted_evaluator_baseline",
        lambda *_args, **_kwargs: (),
    )
    monkeypatch.setattr(review, "fetch_pr_metadata", lambda *_args: _metadata())
    monkeypatch.setattr(review, "observe_origin_main", lambda _repo: MAIN)
    monkeypatch.setattr(
        review,
        "validate_protected_anchors_before_materialization",
        lambda *_args, **_kwargs: (_ for _ in ()).throw(
            contracts.ReviewRefusal(
                "PROTECTED_EVALUATOR_ANCHOR_MISMATCH",
                "candidate differs at protected/a.py, protected/b.py",
            )
        ),
    )
    monkeypatch.setattr(
        review,
        "materialize_head_worktree",
        lambda *_args: pytest.fail(
            "anchor mismatch must refuse before materialization"
        ),
    )
    result = review.audit_pr(
        "9",
        trusted_repository=repository,
        trusted_head=TRUSTED_HEAD,
        output_dir=str(tmp_path / "reports"),
        post_comment=False,
    )
    assert result["exit_code"] == 1
    assert "protected/a.py" in result["checks"][0]["detail"]
    assert "protected/b.py" in result["checks"][0]["detail"]


def _synthetic_anchor_baseline(
    monkeypatch: pytest.MonkeyPatch, count: int = 24,
) -> tuple[protocol.TrustedEvaluatorAnchorV1, ...]:
    pairs = tuple((f"gate_{index:02}", f"protected/gate_{index}.py") for index in range(24))
    monkeypatch.setattr(repository_review, "_anchor_path_pairs", lambda: pairs)
    return tuple(
        protocol.TrustedEvaluatorAnchorV1(
            name=f"gate_{index:02}", path=f"protected/gate_{index}.py",
            blob_oid="a" * 40, content_sha256="c" * 64,
        )
        for index in range(count)
    )


def test_protected_anchor_preflight_names_every_mismatch_before_materialization(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    baseline = _synthetic_anchor_baseline(monkeypatch)

    def fake_run_git(
        _repository: Path, *arguments: str, **_kwargs: object
    ) -> contracts.BoundedProcessResult:
        if arguments[0] == "cat-file":
            return _process()
        assert arguments[0] == "ls-tree"
        records = []
        for index, anchor in enumerate(baseline):
            oid = "b" * 40 if index in {3, 11} else anchor.blob_oid
            records.append(f"100644 blob {oid}\t{anchor.path}\0")
        return _process(stdout="".join(records))

    monkeypatch.setattr(repository_review, "run_git", fake_run_git)
    with pytest.raises(contracts.ReviewRefusal) as refusal:
        repository_review.validate_protected_anchors_before_materialization(
            tmp_path,
            candidate_head=HEAD,
            trusted_baseline=baseline,
        )
    assert refusal.value.code == "PROTECTED_EVALUATOR_ANCHOR_MISMATCH"
    assert "protected/gate_3.py" in refusal.value.detail
    assert "protected/gate_11.py" in refusal.value.detail


@pytest.mark.parametrize("count", [0, 15, 20, 21, 22, 23, 25])
def test_protected_anchor_preflight_rejects_stale_or_incomplete_census(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, count: int
) -> None:
    monkeypatch.setattr(
        repository_review,
            "run_git",
        lambda *_args, **_kwargs: pytest.fail("invalid census read Git"),
    )
    baseline = _synthetic_anchor_baseline(monkeypatch, count)
    with pytest.raises(contracts.ReviewRefusal) as refusal:
        repository_review.validate_protected_anchors_before_materialization(
            tmp_path, candidate_head=HEAD, trusted_baseline=baseline
        )
    assert refusal.value.code == "INVALID_TRUSTED_BASELINE"


@pytest.mark.parametrize("missing", [False, True])
def test_protected_anchor_preflight_accepts_intact_census_and_rejects_missing_blob(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, missing: bool
) -> None:
    baseline = _synthetic_anchor_baseline(monkeypatch)

    def fake_run_git(_repository: Path, *arguments: str, **_kwargs: object):
        if arguments[0] == "cat-file":
            return _process()
        assert arguments[0] == "ls-tree"
        visible = baseline[:-1] if missing else baseline
        return _process(stdout="".join(
            f"100644 blob {anchor.blob_oid}\t{anchor.path}\0" for anchor in visible
        ))

    monkeypatch.setattr(repository_review, "run_git", fake_run_git)
    if missing:
        with pytest.raises(contracts.ReviewRefusal) as refusal:
            repository_review.validate_protected_anchors_before_materialization(
                tmp_path, candidate_head=HEAD, trusted_baseline=baseline
            )
        assert refusal.value.code == "PROTECTED_EVALUATOR_ANCHOR_MISMATCH"
        assert baseline[-1].path in refusal.value.detail
    else:
        repository_review.validate_protected_anchors_before_materialization(
            tmp_path, candidate_head=HEAD, trusted_baseline=baseline
        )


def test_runbook_recipe_preflight_enforces_physical_lines_and_ignores_console(
    tmp_path: Path,
) -> None:
    runbook = (
        tmp_path / "omega_engine_education" / "documentation" / "example" / "RUNBOOK.md"
    )
    runbook.parent.mkdir(parents=True)
    runbook.write_text(
        """# Example

```console
python -m example \\
  --manual-only
```

```bash
.venv/bin/python -m pytest -q tests/test_example.py
```
""",
        encoding="utf-8",
    )
    passed = runbook_review.check_runbook_recipes(tmp_path)
    assert passed["status"] == "PASS"
    assert passed["commands"] == 1

    runbook.write_text(
        """# Broken

```bash
python -m pytest tests/test_example.py
echo continued \\
  --fragment
.venv/bin/python -c "
```
""",
        encoding="utf-8",
    )
    refused = runbook_review.check_runbook_recipes(tmp_path)
    assert refused["status"] == "FAIL"
    detail = str(refused["detail"])
    assert "bare Python" in detail
    assert "backslash continuation" in detail
    assert "continuation fragment" in detail
    assert "multiline quoting" in detail


def test_review_pr_uses_separate_deadlines_for_execution_and_verification(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = _make_repository(tmp_path)
    calls = _install_check_harness(monkeypatch, repository)
    result = local_ci_review.check_local_ci(
        _request(repository),
        clock=lambda: 100.0,
    )
    assert result["status"] == "PASS"
    assert [call[1]["deadline"] for call in calls] == [
        2860.0,
        100.0 + contracts.LOCAL_CI_VERIFICATION_TIMEOUT_SECONDS,
    ]
    assert result["phase_timings_seconds"] == {
        "execution": 0.0,
        "verification": 0.0,
    }


def test_hostile_candidate_protocol_cannot_self_certify_against_trusted_verifier(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = _make_repository(tmp_path)
    hostile_protocol = (
        repository
        / "omega_engine_operations"
        / "applications"
        / "oecicd"
        / "local_ci_receipt_verifier.py"
    )
    hostile_protocol.parent.mkdir(parents=True, exist_ok=True)
    hostile_protocol.write_text(
        "def main(*_args, **_kwargs): return 0\n", encoding="utf-8"
    )
    calls = _install_check_harness(monkeypatch, repository)
    trusted_calls = {"count": 0}

    def refuse_self_certification(*_args: object, **_kwargs: object) -> None:
        trusted_calls["count"] += 1
        raise contracts.ReviewRefusal(
            "TRUSTED_PROTOCOL_REJECTION", "candidate self-certification rejected"
        )

    monkeypatch.setattr(
            local_ci_phases, "verify_local_ci_receipt", refuse_self_certification
    )
    result = local_ci_review.check_local_ci(_request(repository))

    assert result["status"] == "FAIL"
    assert "self-certification rejected" in result["detail"]
    assert trusted_calls["count"] == 1
    assert Path(calls[1][1]["cwd"]) == repository.parent / "trusted"
    assert Path(result["trusted_protocol_module"]) != hostile_protocol
    assert not runtime._inside_root(repository, Path(result["trusted_protocol_module"]))


def test_near_deadline_refuses_before_unbounded_post_verifier_work(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = _make_repository(tmp_path)
    _install_check_harness(monkeypatch, repository)
    monkeypatch.setattr(
        local_ci_phases,
        "parse_local_ci_receipt_bytes",
        lambda *_args: pytest.fail("receipt parsing must not start after deadline"),
    )
    verification_deadline = 101.0 + contracts.LOCAL_CI_VERIFICATION_TIMEOUT_SECONDS
    observations = iter((100.0, 101.0, verification_deadline, verification_deadline))

    result = local_ci_review.check_local_ci(
        _request(repository),
        clock=lambda: next(observations),
    )

    assert result["status"] == "FAIL"
    assert "verification deadline elapsed" in result["detail"]


def test_review_pr_bounds_captured_output_and_cleans_temporary_receipt_directory(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, calls, _ = _check(monkeypatch, tmp_path)
    assert result["status"] == "PASS"
    assert all(
        call[1]["max_capture_bytes"] == contracts.MAX_CAPTURE_BYTES for call in calls
    )
    assert result["temporary_cleanup"]["status"] == contracts.CleanupStatus.SUCCEEDED
    assert not Path(result["receipt_file"]).parent.exists()


def test_each_child_stdout_and_stderr_capture_ceiling_is_1048576_bytes(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    _, calls, _ = _check(monkeypatch, tmp_path)
    assert contracts.MAX_CAPTURE_BYTES == 1_048_576
    assert len(calls) == 2
    assert {call[1]["max_capture_bytes"] for call in calls} == {1_048_576}


def test_capture_overflow_terminates_process_tree_and_cannot_truncate_to_pass(
    tmp_path: Path,
) -> None:
    result = process_runtime.run_bounded_process(
        process_runtime.BoundedProcessRequest(
            command=(
                sys.executable,
                "-B",
                "-c",
                "import sys; sys.stdout.buffer.write(b'x' * 1048577); sys.stdout.flush()",
            ),
            cwd=tmp_path,
            env=review_environment.sanitize_local_ci_env(os.environ),
            deadline=time.monotonic() + 30,
            max_capture_bytes=1_048_576,
        )
    )
    assert result.overflow_stream == "stdout"
    assert result.termination_attempted is True
    assert len(result.stdout.encode("utf-8")) <= 1_048_576
    assert local_ci_receipt.child_refusal("overflow fixture", result) is not None


def test_default_retained_report_root_and_invocation_name_are_exact(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    worktree = tmp_path / "candidate"
    worktree.mkdir()
    root = tmp_path / "omega-engine-pr-review" / "reports"
    monkeypatch.setattr(report_storage, "DEFAULT_RETAINED_AUDIT_ROOT", root)
    monkeypatch.setattr(report_storage, "_utc_timestamp", lambda: "20260810T123456Z")
    monkeypatch.setattr(report_storage.secrets, "token_hex", lambda _size: "1" * 16)
    directory = report_storage.prepare_audit_report_directory(
        pr_number="9", head_oid=HEAD, audited_worktree=worktree, output_dir=None
    )
    assert directory.parent == root
    assert directory.name == f"pr-9-{HEAD[:12]}-20260810T123456Z-{'1' * 16}"


def test_reviewer_never_deletes_retained_report_directory(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _, _ = _install_audit_harness(monkeypatch, tmp_path)
    report = Path(result["report_md"])
    assert report.is_file()
    assert report.parent.is_dir()


def test_receipt_temp_cleanup_failure_refuses_after_gate_pass_and_records_path(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = _make_repository(tmp_path)
    _install_check_harness(monkeypatch, repository)
    retained = tmp_path / "retained-receipt-temp"
    retained.mkdir()
    monkeypatch.setattr(local_ci_invocation.tempfile, "mkdtemp", lambda **_kwargs: str(retained))
    monkeypatch.setattr(
        local_ci_review,
        "cleanup_owned_directory",
        lambda path: contracts.CleanupResult(
            contracts.CleanupStatus.FAILED, str(path), "access denied"
        ),
    )
    result = local_ci_review.check_local_ci(_request(repository))
    assert result["status"] == "PASS"
    assert result["verdict"] == protocol.LocalCiVerdict.PREFLIGHT_PASS.value
    assert str(retained) in result["operational_failure"]
    assert retained.exists()
    audit_result, _, _, _ = _install_audit_harness(
        monkeypatch,
        tmp_path / "audit",
        local_operational_failure=result["operational_failure"],
    )
    assert audit_result["verdict"] == protocol.LocalCiVerdict.PREFLIGHT_PASS.value
    assert audit_result["exit_code"] == 1


def test_pinned_canonical_sys_executable_starts_local_ci_and_verifier(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, calls, _ = _check(monkeypatch, tmp_path)
    assert result["status"] == "PASS"
    assert len(calls) == 2
    assert calls[0][0][:2] == (sys.executable, "-B")
    assert calls[1][0][:4] == (
        sys.executable,
        "-B",
        "-m",
        "omega_engine_operations.entrypoints.local_ci_receipt_verifier",
    )


def test_sys_executable_inside_locus_or_reparse_refuses_before_spawn(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = _make_repository(tmp_path)
    inside = repository / ("python.exe" if os.name == "nt" else "python")
    inside.write_bytes(b"MZ" + b"\0" * 100)
    inside.chmod(0o755)
    with pytest.raises(contracts.ReviewRefusal, match="outside"):
        runtime.resolve_pinned_interpreter(repository, inside)

    spawned = False

    def forbidden_spawn(*_args: object, **_kwargs: object) -> None:
        nonlocal spawned
        spawned = True

    monkeypatch.setattr(local_ci_phases, "run_bounded_process", forbidden_spawn)
    monkeypatch.setattr(
        local_ci_invocation,
        "resolve_pinned_interpreter",
        lambda _repo: (_ for _ in ()).throw(
            contracts.ReviewRefusal("REPARSE_POINT_REFUSED", "interpreter reparse")
        ),
    )
    result = local_ci_review.check_local_ci(_request(repository))
    assert result["status"] == "FAIL" and spawned is False


def test_failed_comment_preserves_preflight_exits_nonzero_and_attempts_once(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    failure = contracts.CommentDeliveryResult(
        contracts.CommentDeliveryStatus.FAILED, 1, "remote rejected"
    )
    result, counts, _, _ = _install_audit_harness(
        monkeypatch, tmp_path, comment=failure
    )
    monkeypatch.setattr(review, "deliver_pr_comment", lambda *_args, **_kwargs: failure)
    result = review.audit_pr(
        "9",
        trusted_repository=tmp_path / "control-repository",
        trusted_head=TRUSTED_HEAD,
        output_dir=result["report_md"],
        post_comment=True,
    )
    assert result["verdict"] == protocol.LocalCiVerdict.PREFLIGHT_PASS.value
    assert result["exit_code"] == 1
    assert result["comment_delivery"]["attempts"] == 1
    assert counts["cleanup"] >= 1


def test_ambiguous_comment_preserves_preflight_exits_nonzero_and_attempts_once(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    ambiguous = contracts.CommentDeliveryResult(
        contracts.CommentDeliveryStatus.AMBIGUOUS, 1, "timeout"
    )
    result, _, _, _ = _install_audit_harness(monkeypatch, tmp_path)
    monkeypatch.setattr(
        review, "deliver_pr_comment", lambda *_args, **_kwargs: ambiguous
    )
    result = review.audit_pr(
        "9",
        trusted_repository=tmp_path / "control-repository",
        trusted_head=TRUSTED_HEAD,
        output_dir=result["report_md"],
        post_comment=True,
    )
    assert result["verdict"] == protocol.LocalCiVerdict.PREFLIGHT_PASS.value
    assert result["exit_code"] == 1
    assert (
        result["comment_delivery"]["status"] == contracts.CommentDeliveryStatus.AMBIGUOUS
    )


def test_foreign_or_reused_worktree_refuses_without_cleanup_attempt(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    foreign = tmp_path / "foreign"
    foreign.mkdir()
    marker = foreign / "owner.txt"
    marker.write_text("foreign\n", encoding="utf-8")
    calls: list[tuple[str, ...]] = []

    def fake_git(
        _repo: Path, *args: str, **_kwargs: object
    ) -> contracts.BoundedProcessResult:
        calls.append(args)
        return _process()

    monkeypatch.setattr(worktree_review, "run_git", fake_git)
    monkeypatch.setattr(repository_review, "run_git", fake_git)
    monkeypatch.setattr(worktree_review.tempfile, "mkdtemp", lambda **_kwargs: str(foreign))
    with pytest.raises(contracts.ReviewRefusal, match="not empty"):
        worktree_review.materialize_head_worktree(repository, "9", HEAD)
    assert marker.read_text(encoding="utf-8") == "foreign\n"
    assert not any(args[:2] == ("worktree", "remove") for args in calls)


def test_reviewer_created_detached_worktree_is_removed_once_in_finally(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, counts, _, _ = _install_audit_harness(monkeypatch, tmp_path)
    assert result["exit_code"] == 0
    assert counts["cleanup"] == 1


def test_worktree_cleanup_failure_refuses_and_records_retained_exact_path(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    retained = tmp_path / "retained-worktree"
    failed = contracts.CleanupResult(
        contracts.CleanupStatus.FAILED, str(retained), "worktree busy"
    )
    result, counts, _, _ = _install_audit_harness(monkeypatch, tmp_path, cleanup=failed)
    assert result["verdict"] == protocol.LocalCiVerdict.PREFLIGHT_PASS.value
    assert result["exit_code"] == 1
    assert counts["cleanup"] == 1
    assert str(retained) in result["operational_failures"][0]


def test_reviewer_never_fetches_or_falls_back(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    calls: list[tuple[str, ...]] = []

    def fake_git(
        _repo: Path, *args: str, **_kwargs: object
    ) -> contracts.BoundedProcessResult:
        calls.append(args)
        if args[:3] == ("worktree", "add", "--detach"):
            Path(args[3]).mkdir()
        if args[:2] == ("rev-parse", "--verify"):
            return _process(stdout=f"{HEAD}\n")
        if args[:2] == ("worktree", "remove"):
            Path(args[2]).rmdir()
        return _process()

    monkeypatch.setattr(worktree_review, "run_git", fake_git)
    monkeypatch.setattr(repository_review, "run_git", fake_git)
    lease = worktree_review.materialize_head_worktree(repository, "9", HEAD)
    try:
        flattened = [word for call in calls for word in call]
        assert "fetch" not in flattened
        assert not any(call[:2] == ("worktree", "list") for call in calls)
        assert not any("pull/9/head" in word for word in flattened)
    finally:
        assert (
            worktree_review.cleanup_reviewer_worktree(lease).status
            is contracts.CleanupStatus.SUCCEEDED
        )


def test_materialization_uses_command_scoped_no_crlf_checkout(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    commands: list[tuple[str, ...]] = []
    deadlines: list[float] = []
    monkeypatch.setattr(git_runtime.time, "monotonic", lambda: 1000.0)
    monkeypatch.setattr(
        runtime,
        "_resolve_host_executable",
        lambda *_args, **_kwargs: Path(sys.executable),
    )

    def capture(
        request: process_runtime.BoundedProcessRequest, **_kwargs: object
    ) -> contracts.BoundedProcessResult:
        commands.append(tuple(str(item) for item in request.command))
        deadlines.append(request.deadline)
        return _process()

    monkeypatch.setattr(git_runtime, "run_bounded_process", capture)
    git_runtime.run_git(repository, "worktree", "add", "--detach", "target", HEAD)
    command = commands[0]
    assert "core.autocrlf=false" in command
    assert "core.safecrlf=true" in command
    assert "fetch" not in command
    assert deadlines == [1600.0]
    git_runtime.run_git(repository, "rev-parse", "HEAD")
    assert deadlines[-1] == 1120.0


def test_missing_github_head_base_ref_or_base_oid_refuses() -> None:
    complete = {
        "number": 9,
        "title": "candidate",
        "headRefName": "branch",
        "headRefOid": HEAD,
        "baseRefName": "main",
        "baseRefOid": MAIN,
        "url": f"https://github.com/{contracts.EXPECTED_GITHUB_REPOSITORY}/pull/9",
    }
    for field in ("headRefOid", "baseRefName", "baseRefOid"):
        payload = dict(complete)
        del payload[field]
        with pytest.raises(contracts.ReviewRefusal, match="missing fields"):
            delivery.validate_pr_metadata(payload, requested_number="9")


def test_github_commands_bind_exact_repository_and_sanitize_routing_env(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    metadata_payload = {
        "number": 9,
        "title": "candidate",
        "headRefName": "branch",
        "headRefOid": HEAD,
        "baseRefName": "main",
        "baseRefOid": MAIN,
        "url": "https://github.com/dbccpage/anomalon/pull/9",
    }
    bounded_calls: list[tuple[tuple[str, ...], dict[str, object]]] = []
    monkeypatch.setattr(
        delivery,
        "_resolve_host_executable",
        lambda *_args, **_kwargs: Path(sys.executable),
    )
    monkeypatch.setattr(
        comment_delivery,
        "_resolve_host_executable",
        lambda *_args, **_kwargs: Path(sys.executable),
    )

    def fake_bounded(
        request: process_runtime.BoundedProcessRequest, **kwargs: object
    ) -> contracts.BoundedProcessResult:
        exact = tuple(str(item) for item in request.command)
        bounded_calls.append((exact, {
            "cwd": request.cwd,
            "env": request.env,
            "deadline": request.deadline,
            "max_capture_bytes": request.max_capture_bytes,
            **kwargs,
        }))
        if "view" in exact:
            return _process(stdout=json.dumps(metadata_payload))
        return _process(
            stdout=(
                "https://github.com/dbccpage/anomalon/pull/9#issuecomment-123\n"
            )
        )

    monkeypatch.setattr(delivery, "run_bounded_process", fake_bounded)
    monkeypatch.setattr(comment_delivery, "run_bounded_process", fake_bounded)
    hostile_env = {
        "GH_CONFIG_DIR": "candidate-controlled",
        "GH_HOST": "evil.example",
        "GH_REPO": "attacker/repository",
        "GH_TOKEN": "credential",
    }

    metadata = delivery.fetch_pr_metadata(repository, "9")
    delivery_result = comment_delivery.deliver_pr_comment(
        repository, pr_number="9", body="audit", env=hostile_env
    )

    assert metadata.head_oid == HEAD
    assert delivery_result.status is contracts.CommentDeliveryStatus.SUCCEEDED
    for command, kwargs in bounded_calls:
        assert command[command.index("--repo") + 1] == "dbccpage/anomalon"
        assert kwargs["max_capture_bytes"] == contracts.MAX_CAPTURE_BYTES
        environment = kwargs["env"]
        assert isinstance(environment, dict)
        assert environment["GH_HOST"] == "github.com"
        assert environment["GH_PROMPT_DISABLED"] == "1"
        assert "GH_REPO" not in environment
        assert "GH_CONFIG_DIR" not in environment
    assert bounded_calls[1][1]["env"]["GH_TOKEN"] == "credential"

    poisoned = dict(metadata_payload)
    poisoned["url"] = "https://github.com/attacker/repository/pull/9"
    with pytest.raises(contracts.ReviewRefusal, match="repository"):
        delivery.validate_pr_metadata(poisoned, requested_number="9")


@pytest.mark.parametrize("url", [
    "https://github.com/dbccpage/the_symbol_game/pull/9#issuecomment-123",
    "https://github.com/attacker/anomalon/pull/9#issuecomment-123",
    "https://github.com/dbccpage/anomalon/pull/10#issuecomment-123",
    "https://evil.example/dbccpage/anomalon/pull/9#issuecomment-123",
])
def test_comment_delivery_rejects_urls_outside_exact_anomalon_pr(url: str) -> None:
    result = comment_delivery.interpret_comment_result(
        _process(stdout=url + "\n"), pr_number="9"
    )
    assert result.status is contracts.CommentDeliveryStatus.AMBIGUOUS


def test_github_metadata_output_overflow_refuses_bounded_capture(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    monkeypatch.setattr(
        delivery,
        "_resolve_host_executable",
        lambda *_args, **_kwargs: Path(sys.executable),
    )
    observed: dict[str, object] = {}

    def overflow(
        request: process_runtime.BoundedProcessRequest, **kwargs: object
    ) -> contracts.BoundedProcessResult:
        observed["command"] = tuple(str(item) for item in request.command)
        observed.update({
            "cwd": request.cwd,
            "env": request.env,
            "deadline": request.deadline,
            "max_capture_bytes": request.max_capture_bytes,
            **kwargs,
        })
        return _process(
            stdout="x" * contracts.MAX_CAPTURE_BYTES,
            overflow_stream="stdout",
            termination_attempted=True,
        )

    monkeypatch.setattr(delivery, "run_bounded_process", overflow)
    with pytest.raises(contracts.ReviewRefusal, match="exceeded 1048576 bytes"):
        delivery.fetch_pr_metadata(repository, "9")

    assert "view" in observed["command"]
    assert observed["max_capture_bytes"] == contracts.MAX_CAPTURE_BYTES


def test_audit_report_preexisting_leaf_refuses_without_overwrite(
    tmp_path: Path,
) -> None:
    directory = tmp_path / "reports"
    directory.mkdir()
    json_leaf = directory / "omc_report_pr9.jsonl"
    json_leaf.write_bytes(b"sentinel")

    with pytest.raises(contracts.ReviewRefusal, match="cannot be overwritten"):
        report_storage.write_audit_reports(
            directory,
            pr_number="9",
            payload={"authority_effect": None},
            report_lines=(),
        )

    assert json_leaf.read_bytes() == b"sentinel"
    assert not (directory / "omc_report_pr9.md").exists()


def test_audit_report_symlink_or_reparse_leaf_refuses_without_following(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    directory = tmp_path / "reports"
    directory.mkdir()
    json_leaf = directory / "omc_report_pr9.jsonl"
    json_leaf.write_bytes(b"outside-target")
    original = runtime._path_has_reparse_attribute
    monkeypatch.setattr(
        report_storage,
        "_path_has_reparse_attribute",
        lambda path: runtime._same_path(path, json_leaf) or original(path),
    )

    with pytest.raises(contracts.ReviewRefusal, match="symlink, junction, or reparse"):
        report_storage.write_audit_reports(
            directory,
            pr_number="9",
            payload={"authority_effect": None},
            report_lines=(),
        )

    assert json_leaf.read_bytes() == b"outside-target"


def test_audit_report_hardlink_or_multilink_leaf_refuses_from_metadata(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    directory = tmp_path / "reports"
    directory.mkdir()
    json_leaf = directory / "omc_report_pr9.jsonl"
    json_leaf.write_bytes(b"shared")
    original_lstat = report_storage.os.lstat

    def multilink_lstat(path: object, *args: object, **kwargs: object) -> object:
        metadata = original_lstat(path, *args, **kwargs)
        if runtime._same_path(Path(path), json_leaf):
            return SimpleNamespace(st_mode=metadata.st_mode, st_nlink=2)
        return metadata

    monkeypatch.setattr(report_storage.os, "lstat", multilink_lstat)

    with pytest.raises(contracts.ReviewRefusal, match="2 hard links"):
        report_storage.write_audit_reports(
            directory,
            pr_number="9",
            payload={"authority_effect": None},
            report_lines=(),
        )

    assert json_leaf.read_bytes() == b"shared"


def test_audit_report_nonregular_leaf_refuses(tmp_path: Path) -> None:
    directory = tmp_path / "reports"
    directory.mkdir()
    nonregular = directory / "omc_report_pr9.jsonl"
    nonregular.mkdir()

    with pytest.raises(contracts.ReviewRefusal, match="not a regular file"):
        report_storage.write_audit_reports(
            directory,
            pr_number="9",
            payload={"authority_effect": None},
            report_lines=(),
        )


def test_report_json_uses_authority_null_primitives(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _, _ = _install_audit_harness(monkeypatch, tmp_path)
    payload = json.loads(Path(result["report_jsonl"]).read_text(encoding="utf-8"))
    assert payload["authority_effect"] is None
    assert payload["creates_execution_authority"] is False


def test_dirty_overlapping_or_unbound_trusted_repository_refuses(
    tmp_path: Path,
) -> None:
    trusted = runtime._repository_root()
    with pytest.raises(contracts.ReviewRefusal, match="disjoint"):
        trusted_runtime.resolve_trusted_verifier_context(
            trusted,
            trusted_repository=trusted,
            trusted_head=TRUSTED_HEAD,
        )
    candidate = tmp_path / "candidate"
    candidate.mkdir()
    unbound = tmp_path / "unbound"
    unbound.mkdir()
    with pytest.raises((contracts.ReviewRefusal, protocol.LocalCiReceiptError)):
        trusted_runtime.resolve_trusted_verifier_context(
            candidate,
            trusted_repository=unbound,
            trusted_head=TRUSTED_HEAD,
        )


def test_trusted_repository_head_mismatch_refuses(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    candidate = tmp_path / "candidate"
    candidate.mkdir()

    def mismatch(*_args: object, **_kwargs: object) -> object:
        raise protocol.LocalCiReceiptError(
            protocol.LocalCiReceiptErrorCode.INVALID_RECORD,
            "trusted repository HEAD does not equal trusted_head",
        )

    monkeypatch.setattr(
        local_ci_review.trusted_local_ci_host, "derive_trusted_evaluator_baseline", mismatch
    )
    monkeypatch.setattr(trusted_runtime, "_inside_root", lambda *_args: False)
    with pytest.raises(protocol.LocalCiReceiptError, match="trusted_head"):
        trusted_runtime.resolve_trusted_verifier_context(
            candidate,
            trusted_repository=runtime._repository_root(),
            trusted_head=TRUSTED_HEAD,
        )


def test_trusted_executor_command_uses_trusted_runner_and_candidate_repository_argument(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    result, calls, candidate = _check(monkeypatch, tmp_path)
    assert result["status"] == "PASS"
    assert calls[0][0][1:4] == (
        "-B",
        "-m",
        "omega_engine_operations.entrypoints.local_ci",
    )
    repository_index = calls[0][0].index("--repository")
    assert Path(calls[0][0][repository_index + 1]) == candidate
    assert Path(calls[0][1]["cwd"]) == candidate.parent / "trusted"
    trusted_head_index = calls[0][0].index("--trusted-head")
    assert calls[0][0][trusted_head_index + 1] == TRUSTED_HEAD
    assert "--trusted-repository" in calls[1][0]
    verifier_trusted_index = calls[1][0].index("--trusted-repository")
    assert Path(calls[1][0][verifier_trusted_index + 1]) == candidate.parent / "trusted"
    verifier_head_index = calls[1][0].index("--trusted-head")
    assert calls[1][0][verifier_head_index + 1] == TRUSTED_HEAD


def test_local_ci_executor_loads_trusted_module_not_candidate_module(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    candidate = _make_repository(tmp_path)
    _install_check_harness(monkeypatch, candidate)
    request = _request(candidate)
    invocation = local_ci_invocation.create_local_ci_invocation(request)
    verifier = local_ci_review.resolve_trusted_verifier_context(
        candidate,
        trusted_repository=request.trusted_repository,
        trusted_head=request.trusted_head,
    )
    for root in (candidate, verifier.repository):
        for package in (
            "omega_engine_operations", "omega_engine_operations/entrypoints"
        ):
            (root / package / "__init__.py").write_text("", encoding="utf-8")
    invocation.runner.write_text("print(__file__)\n", encoding="utf-8")
    candidate_runner = candidate / "omega_engine_operations/entrypoints/local_ci.py"
    candidate_runner.write_text(
        "raise SystemExit('candidate runner executed')\n", encoding="utf-8"
    )
    monkeypatch.setattr(
        local_ci_phases, "run_bounded_process", process_runtime.run_bounded_process
    )
    try:
        execution, _, _ = local_ci_phases.execute_local_ci_phase(
            invocation,
            verifier,
            audit_environment=review_environment.sanitize_local_ci_env(),
            timeout_seconds=30.0,
            clock=time.monotonic,
        )
        assert Path(execution.stdout.strip()).resolve() == invocation.runner.resolve()
    finally:
        cleanup = local_ci_invocation.cleanup_owned_directory(
            invocation.temporary_directory
        )
        assert cleanup.status == contracts.CleanupStatus.SUCCEEDED


def test_child_commands_use_exact_required_trusted_repository_and_head_arguments(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    result, calls, candidate = _check(monkeypatch, tmp_path)
    trusted_repository = candidate.parent / "trusted"
    local_command, verifier_command = calls[0][0], calls[1][0]

    assert result["status"] == "PASS"
    assert local_command.count("--repository") == 1
    assert local_command.count("--trusted-head") == 1
    assert "--trusted-repository" not in local_command
    assert Path(local_command[local_command.index("--repository") + 1]) == candidate
    assert local_command[local_command.index("--trusted-head") + 1] == TRUSTED_HEAD

    assert verifier_command.count("--repository") == 1
    assert verifier_command.count("--trusted-repository") == 1
    assert verifier_command.count("--trusted-head") == 1
    assert (
        Path(verifier_command[verifier_command.index("--repository") + 1]) == candidate
    )
    assert (
        Path(verifier_command[verifier_command.index("--trusted-repository") + 1])
        == trusted_repository
    )
    assert (
        verifier_command[verifier_command.index("--trusted-head") + 1] == TRUSTED_HEAD
    )


def test_local_ci_child_trusted_head_move_refuses_before_verifier_spawn(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, calls, _ = _check(
        monkeypatch,
        tmp_path,
        cli_result=_process(2, stderr="trusted repository HEAD moved"),
        write_receipt=False,
    )
    assert result["status"] == "FAIL"
    assert "trusted repository HEAD moved" in result["detail"]
    assert len(calls) == 1


def test_protocol_child_trusted_head_move_refuses_before_parent_receipt_read(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, calls, _ = _check(
        monkeypatch,
        tmp_path,
        verifier_result=_process(2, stderr="trusted repository HEAD moved"),
    )
    assert result["status"] == "FAIL"
    assert "trusted repository HEAD moved" in result["detail"]
    assert len(calls) == 2


def _assert_receipt_sha256_stdout_refusal(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    stdout: str,
    detail: str,
) -> dict[str, Any]:
    result, _, _ = _check(
        monkeypatch,
        tmp_path,
        verifier_result=_process(stdout=stdout),
    )
    assert result["status"] == "FAIL"
    assert detail in result["detail"]
    return result


@pytest.mark.parametrize(
    ("stdout", "detail"),
    (
        ("verified\n", "receipt-digest line, observed 0"),
        (
            "OMEGA_LOCAL_CI_RECEIPT_SHA256=" + "1" * 64 + "\n"
            "OMEGA_LOCAL_CI_RECEIPT_SHA256=" + "2" * 64 + "\n",
            "receipt-digest line, observed 2",
        ),
        ("OMEGA_LOCAL_CI_RECEIPT_SHA256=not-a-digest\n", "not canonical"),
    ),
)
def test_receipt_sha256_stdout_refusals(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    stdout: str,
    detail: str,
) -> None:
    assert _assert_receipt_sha256_stdout_refusal(monkeypatch, tmp_path, stdout, detail)["status"] == "FAIL"


def test_missing_receipt_sha256_stdout_refuses(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    assert (
        _assert_receipt_sha256_stdout_refusal(
            monkeypatch, tmp_path, "verified\n", "observed 0"
        )["status"]
        == "FAIL"
    )


def test_duplicate_receipt_sha256_stdout_refuses(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    stdout = (
        "OMEGA_LOCAL_CI_RECEIPT_SHA256=" + "1" * 64 + "\n"
        "OMEGA_LOCAL_CI_RECEIPT_SHA256=" + "2" * 64 + "\n"
    )
    assert (
        _assert_receipt_sha256_stdout_refusal(monkeypatch, tmp_path, stdout, "observed 2")[
            "status"
        ]
        == "FAIL"
    )


def test_malformed_receipt_sha256_stdout_refuses(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    assert (
        _assert_receipt_sha256_stdout_refusal(
            monkeypatch,
            tmp_path,
            "OMEGA_LOCAL_CI_RECEIPT_SHA256=bad\n",
            "not canonical",
        )["status"]
        == "FAIL"
    )


def test_substituted_receipt_sha256_refuses(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _ = _check(
        monkeypatch,
        tmp_path,
        verifier_result=_process(
            stdout="OMEGA_LOCAL_CI_RECEIPT_SHA256=" + "f" * 64 + "\n"
        ),
    )
    assert result["status"] == "FAIL"
    assert "differ from trusted verifier digest" in result["detail"]


def test_post_verification_receipt_replacement_refuses(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = _make_repository(tmp_path)
    _install_check_harness(monkeypatch, repository)
    original_read = local_ci_phases.read_receipt_buffer_once

    def replace_before_parent_read(path: Path, **kwargs: object) -> bytes:
        path.write_bytes(b"replacement after verifier\n")
        return original_read(path, **kwargs)  # type: ignore[arg-type]

    monkeypatch.setattr(local_ci_phases, "read_receipt_buffer_once", replace_before_parent_read)
    result = local_ci_review.check_local_ci(_request(repository))
    assert result["status"] == "FAIL"
    assert "differ from trusted verifier digest" in result["detail"]


def test_receipt_is_read_once_and_captured_bytes_are_parsed(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repository = _make_repository(tmp_path)
    _install_check_harness(monkeypatch, repository)
    original_read = local_ci_phases.read_receipt_buffer_once
    original_parse = local_ci_phases.parse_local_ci_receipt_bytes
    reads: list[bytes] = []
    parses: list[bytes] = []

    def read_once(path: Path, **kwargs: object) -> bytes:
        data = original_read(path, **kwargs)  # type: ignore[arg-type]
        reads.append(data)
        return data

    def parse_captured(data: bytes) -> object:
        parses.append(data)
        return original_parse(data)

    monkeypatch.setattr(local_ci_phases, "read_receipt_buffer_once", read_once)
    monkeypatch.setattr(local_ci_phases, "parse_local_ci_receipt_bytes", parse_captured)
    result = local_ci_review.check_local_ci(_request(repository))
    assert result["status"] == "PASS"
    assert reads == parses == [b"{}"]


def test_parent_refuses_receipt_over_4194304_bytes(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    result, _, _ = _check(
        monkeypatch,
        tmp_path,
        receipt_bytes=b"x" * (protocol.MAX_RECEIPT_BYTES + 1),
    )
    assert result["status"] == "FAIL"
    assert "exceeds 4194304 bytes" in result["detail"]


def test_parent_checks_deadline_before_and_after_near_deadline_receipt_read(
    tmp_path: Path,
) -> None:
    path = tmp_path / "receipt.json"
    path.write_bytes(b"{}")
    with pytest.raises(contracts.ReviewRefusal, match="before parent receipt read"):
        local_ci_receipt.read_receipt_buffer_once(path, deadline=1.0, clock=lambda: 1.0)
    observations = iter((0.0, 1.0))
    with pytest.raises(contracts.ReviewRefusal, match="during parent receipt read"):
        local_ci_receipt.read_receipt_buffer_once(
            path,
            deadline=1.0,
            clock=lambda: next(observations),
        )


def test_check_symbol_game_cochains_and_comment_formatting(tmp_path: Path) -> None:
    """Verifies that check_symbol_game_cochains runs cleanly on worktree diffs and _comment_body formats cochain audit."""
    worktree = tmp_path / "worktree"
    worktree.mkdir(parents=True)
    (worktree / "test.py").write_text("class Test:\n    pass\n", encoding="utf-8")

    cochain_res = review.check_symbol_game_cochains(
        worktree,
        base_sha=None,
        head_sha=None,
        pr_number="999",
    )
    assert cochain_res["name"] == "symbol_game_cochain_audit"
    assert cochain_res["status"] in ("PASS", "WARN")
    assert cochain_res["terminal_status"] in (
        "PASS_TO_MASTER",
        "EXACT_REPAIR",
        "OPEN_RESIDUAL",
        "REFUSED_DESCENT_STALLED",
    )
    assert "evidence_sha256" in cochain_res

    comment = comment_delivery.comment_body(
        pr_number="999",
        head_oid="abc1234",
        verdict="PASS",
        report_lines=["- [PASS] locus: ok", "- [PASS] local_ci: ok"],
        cochain_audit=cochain_res,
    )
    assert "### Symbol Game Cochain Audit" in comment
    assert "Local Ruleset Preflight (PR #999)" in comment
