"""Fresh-receipt local-CI execution and trusted verification orchestration."""

from __future__ import annotations

import subprocess
import time
from collections.abc import Callable, Mapping
from dataclasses import asdict, dataclass

from omega_engine_operations.domain import cicd as protocol
from omega_engine_operations.infrastructure.cicd import local_ci_host as trusted_local_ci_host

from .review_contracts import (
    LOCAL_CI_REVIEW_TIMEOUT_SECONDS,
    CleanupStatus,
    LocalCiReviewerInvocation,
    LocalCiReviewRequest,
    ReviewRefusal,
    TrustedVerifierContext,
)
from .review_environment import sanitize_local_ci_env
from .review_local_ci_invocation import cleanup_owned_directory, create_local_ci_invocation
from .review_local_ci_phases import execute_local_ci_phase, verify_local_ci_phase
from .review_local_ci_receipt import receipt_summary
from .review_trusted_runtime import resolve_trusted_verifier_context


@dataclass(slots=True)
class _LocalCiCheckState:
    result: dict[str, object]
    invocation: LocalCiReviewerInvocation | None = None
    trusted_verifier: TrustedVerifierContext | None = None
    verifier_command: tuple[str, ...] | None = None
    execution_started: float | None = None
    execution_finished: float | None = None
    verification_started: float | None = None
    verification_finished: float | None = None


def check_local_ci(
    request: LocalCiReviewRequest,
    *,
    env: Mapping[str, str] | None = None,
    clock: Callable[[], float] = time.monotonic,
) -> dict:
    state = _LocalCiCheckState(result=_initial_result())
    try:
        _validate_review_timeout(request.timeout_seconds)
        state.invocation = create_local_ci_invocation(request)
        state.trusted_verifier = _prepare_trusted_verifier(state.invocation)
        audit_environment = sanitize_local_ci_env(env)
        execution, state.execution_started, state.execution_finished = execute_local_ci_phase(
            state.invocation,
            state.trusted_verifier,
            audit_environment=audit_environment,
            timeout_seconds=float(request.timeout_seconds),
            clock=clock,
        )
        (
            receipt,
            results_digest,
            receipt_digest,
            state.verifier_command,
            state.verification_started,
            state.verification_finished,
        ) = verify_local_ci_phase(
            state.invocation,
            state.trusted_verifier,
            execution,
            audit_environment=audit_environment,
            clock=clock,
            started=state.execution_finished,
        )
        _record_local_ci_success(
            state, execution.returncode, receipt, results_digest, receipt_digest
        )
    except (
        OSError,
        ReviewRefusal,
        protocol.LocalCiReceiptError,
        subprocess.SubprocessError,
        ValueError,
    ) as error:
        state.result.update({"status": "FAIL", "detail": str(error), "verdict": None})
    finally:
        _finalize_local_ci_check(state, clock=clock)
    return state.result


def _initial_result() -> dict[str, object]:
    return {
        "name": "local_ci",
        "status": "FAIL",
        "detail": "local CI did not complete",
        "verdict": None,
        "authority_effect": None,
        "creates_execution_authority": False,
    }


def _validate_review_timeout(timeout_seconds: float) -> None:
    if type(timeout_seconds) not in {int, float} or not (
        0 < float(timeout_seconds) <= LOCAL_CI_REVIEW_TIMEOUT_SECONDS
    ):
        raise ReviewRefusal(
            "INVALID_REVIEW_TIMEOUT", "review timeout must be in (0, 2760] seconds"
        )


def _prepare_trusted_verifier(
    invocation: LocalCiReviewerInvocation,
) -> TrustedVerifierContext:
    verifier = resolve_trusted_verifier_context(
        invocation.repository,
        trusted_repository=invocation.trusted_repository,
        trusted_head=invocation.trusted_head,
    )
    trusted_local_ci_host.validate_candidate_evaluator_anchors(
        invocation.repository,
        candidate_head=invocation.expected_head,
        trusted_baseline=verifier.evaluator_baseline,
    )
    return verifier


def _record_local_ci_success(
    state: _LocalCiCheckState,
    returncode: int,
    receipt: protocol.LocalCiExecutionReceiptV3,
    results_digest: str,
    receipt_digest: str,
) -> None:
    assert state.execution_started is not None and state.execution_finished is not None
    assert state.verification_started is not None and state.verification_finished is not None
    state.result.update(
        {
            "status": "PASS",
            "detail": "canonical local CI and external protocol verification passed "
            f"with {receipt.verdict.value}",
            "verdict": receipt.verdict.value,
            "exit_code": returncode,
            "results_sha256": results_digest,
            "receipt_sha256": receipt_digest,
            "receipt": receipt_summary(receipt),
            "phase_timings_seconds": {
                "execution": state.execution_finished - state.execution_started,
                "verification": state.verification_finished - state.verification_started,
            },
        }
    )


def _finalize_local_ci_check(
    state: _LocalCiCheckState, *, clock: Callable[[], float]
) -> None:
    _record_incomplete_timings(state, clock=clock)
    if state.invocation is None:
        return
    cleanup = cleanup_owned_directory(state.invocation.temporary_directory)
    verifier = state.trusted_verifier
    state.result.update(
        {
            "expected_head": state.invocation.expected_head,
            "expected_main": state.invocation.expected_main,
            "nonce": state.invocation.nonce,
            "runner": str(state.invocation.runner),
            "interpreter": str(state.invocation.interpreter),
            "command": list(state.invocation.command),
            "verifier_command": list(state.verifier_command) if state.verifier_command else None,
            "trusted_verifier_repository": str(verifier.repository) if verifier else None,
            "trusted_protocol_module": str(verifier.protocol_module) if verifier else None,
            "trusted_host_module": str(verifier.host_module) if verifier else None,
            "trusted_head": verifier.head_oid if verifier else None,
            "receipt_file": str(state.invocation.receipt_file),
            "temporary_cleanup": asdict(cleanup),
        }
    )
    if cleanup.status is CleanupStatus.FAILED:
        state.result["operational_failure"] = (
            "receipt temporary cleanup failed after evaluation: "
            f"{cleanup.detail}; retained={cleanup.path}"
        )


def _record_incomplete_timings(
    state: _LocalCiCheckState, *, clock: Callable[[], float]
) -> None:
    if state.execution_started is None or "phase_timings_seconds" in state.result:
        return
    now = clock()
    execution_end = state.execution_finished or state.verification_started or now
    verification = 0.0
    if state.verification_started is not None:
        verification = max(
            0.0, (state.verification_finished or now) - state.verification_started
        )
    state.result["phase_timings_seconds"] = {
        "execution": max(0.0, execution_end - state.execution_started),
        "verification": verification,
    }
