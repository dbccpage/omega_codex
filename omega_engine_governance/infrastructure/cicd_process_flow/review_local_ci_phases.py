"""Execution and independent receipt-verification phases."""

from __future__ import annotations

import hashlib
from collections.abc import Callable, Mapping

from omega_engine_operations.domain import cicd as protocol
from omega_engine_operations.infrastructure.cicd import local_ci_host as trusted_local_ci_host
from omega_engine_operations.infrastructure.cicd.serialization import parse_local_ci_receipt_bytes
from omega_engine_operations.use_cases.cicd.receipt_verifier import verify_local_ci_receipt

from .review_contracts import (
    _PASS_VERDICTS,
    LOCAL_CI_VERIFICATION_TIMEOUT_SECONDS,
    BoundedProcessResult,
    LocalCiReviewerInvocation,
    ReviewRefusal,
    TrustedVerifierContext,
)
from .review_local_ci_receipt import (
    child_refusal,
    parse_external_receipt_digest,
    parse_external_results_digest,
    read_receipt_buffer_once,
)
from .review_process import BoundedProcessRequest, run_bounded_process


def execute_local_ci_phase(
    invocation: LocalCiReviewerInvocation,
    verifier: TrustedVerifierContext,
    *,
    audit_environment: Mapping[str, str],
    timeout_seconds: float,
    clock: Callable[[], float],
) -> tuple[BoundedProcessResult, float, float]:
    started = clock()
    deadline = started + timeout_seconds
    trusted_local_ci_host.validate_candidate_evaluator_anchors(
        invocation.repository,
        candidate_head=invocation.expected_head,
        trusted_baseline=verifier.evaluator_baseline,
    )
    execution = run_bounded_process(
        BoundedProcessRequest(
            command=invocation.command,
            # -m resolves the runner and its implicit trust root from this checkout.
            # The candidate remains an explicit --repository argument, never code authority.
            cwd=verifier.repository,
            env=audit_environment,
            deadline=deadline,
        ),
        clock=clock,
    )
    if refusal := child_refusal("local_ci", execution):
        raise refusal
    return execution, started, clock()


def verify_local_ci_phase(
    invocation: LocalCiReviewerInvocation,
    verifier: TrustedVerifierContext,
    execution: BoundedProcessResult,
    *,
    audit_environment: Mapping[str, str],
    clock: Callable[[], float],
    started: float | None = None,
) -> tuple[protocol.LocalCiExecutionReceiptV3, str, str, tuple[str, ...], float, float]:
    started = clock() if started is None else started
    deadline = started + LOCAL_CI_VERIFICATION_TIMEOUT_SECONDS
    results_digest = parse_external_results_digest(execution.stdout)
    _assert_receipt_custody(invocation)
    verifier_command = _verifier_command(invocation, verifier, results_digest)
    verification = run_bounded_process(
        BoundedProcessRequest(
            command=verifier_command,
            cwd=verifier.repository,
            env=audit_environment,
            deadline=deadline,
        ),
        clock=clock,
    )
    if refusal := child_refusal("local_ci_receipt_verifier verify", verification):
        raise refusal
    receipt_digest = parse_external_receipt_digest(verification.stdout)
    receipt = _read_and_bind_receipt(
        invocation,
        verifier,
        results_digest,
        receipt_digest,
        deadline=deadline,
        clock=clock,
    )
    finished = clock()
    if finished >= deadline:
        raise ReviewRefusal(
            "TRUSTED_VERIFICATION_TIMEOUT",
            "trusted in-process binding checks exceeded the verification deadline",
        )
    if receipt.verdict.value not in _PASS_VERDICTS:
        raise ReviewRefusal(
            "LOCAL_CI_VERDICT_REFUSED", f"unexpected verdict {receipt.verdict.value}"
        )
    return receipt, results_digest, receipt_digest, verifier_command, started, finished


def _assert_receipt_custody(invocation: LocalCiReviewerInvocation) -> None:
    if not invocation.receipt_file.is_file() or invocation.receipt_file.is_symlink():
        raise ReviewRefusal(
            "CURRENT_RECEIPT_MISSING", "fresh nonce-scoped receipt was not written"
        )
    if tuple(invocation.temporary_directory.iterdir()) != (invocation.receipt_file,):
        raise ReviewRefusal(
            "RECEIPT_CUSTODY_VIOLATION",
            "receipt directory contains bytes outside the exact receipt",
        )


def _verifier_command(
    invocation: LocalCiReviewerInvocation,
    verifier: TrustedVerifierContext,
    results_digest: str,
) -> tuple[str, ...]:
    return (
        str(invocation.interpreter), "-B", "-m",
        "omega_engine_operations.entrypoints.local_ci_receipt_verifier", "verify",
        "--trusted-repository", str(verifier.repository),
        "--trusted-head", verifier.head_oid,
        "--repository", str(invocation.repository),
        "--receipt-file", str(invocation.receipt_file),
        "--expected-head", invocation.expected_head,
        "--expected-main", invocation.expected_main,
        "--nonce", invocation.nonce,
        "--expected-results-sha256", results_digest,
    )


def _read_and_bind_receipt(
    invocation: LocalCiReviewerInvocation,
    verifier: TrustedVerifierContext,
    results_digest: str,
    receipt_digest: str,
    *,
    deadline: float,
    clock: Callable[[], float],
) -> protocol.LocalCiExecutionReceiptV3:
    receipt_bytes = read_receipt_buffer_once(
        invocation.receipt_file, deadline=deadline, clock=clock
    )
    if hashlib.sha256(receipt_bytes).hexdigest() != receipt_digest:
        raise ReviewRefusal(
            "RECEIPT_DIGEST_SUBSTITUTION",
            "parent receipt bytes differ from trusted verifier digest",
        )
    receipt = parse_local_ci_receipt_bytes(receipt_bytes)
    if receipt.results_sha256 != results_digest:
        raise ReviewRefusal(
            "RESULTS_DIGEST_SUBSTITUTION",
            "trusted receipt digest differs from external stdout digest",
        )
    inputs = trusted_local_ci_host.observe_local_ci_verification_inputs(
        invocation.repository,
        receipt=receipt,
        expected_results_sha256=results_digest,
    )
    if inputs.evaluator_anchors != verifier.evaluator_baseline:
        raise ReviewRefusal(
            "TRUSTED_BASELINE_MISMATCH",
            "independently observed candidate anchors differ from trusted baseline",
        )
    return verify_local_ci_receipt(
        receipt,
        expected_head=invocation.expected_head,
        expected_main=invocation.expected_main,
        nonce=invocation.nonce,
        verification_inputs=inputs,
    )
