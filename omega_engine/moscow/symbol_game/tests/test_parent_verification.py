"""Parent-side verdict recomputation: a signed child assertion never authorizes acceptance.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import hmac

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_pfp.domain.ports.process_sandbox import SandboxExecutionResult, SandboxOutcomeKind
from omega_engine_pfp.gate import CandidateEvaluationGateV1, EvaluationDisposition
from omega_engine_pfp.parent_verification import (
    OutputComparisonVerifier,
    VerificationCase,
    VerificationRecord,
)

CLOSURE = "sha256:" + "c" * 64
CAND_A = "sha256:" + "a" * 64
CAND_B = "sha256:" + "b" * 64


class _FakeSandbox:
    def __init__(self, stdout_by_arg, outcome=SandboxOutcomeKind.COMPLETED, exit_code=0):
        self._stdout_by_arg = stdout_by_arg
        self._outcome = outcome
        self._exit_code = exit_code

    def execute(self, command, **kwargs):
        return SandboxExecutionResult(
            outcome=self._outcome, exit_code=self._exit_code, stdout=self._stdout_by_arg[command[-1]]
        )


def _cases():
    return [VerificationCase(("2",), "4\n"), VerificationCase(("3",), "9\n")]


def _gate(sandbox, *, require=True):
    verifier = OutputComparisonVerifier(sandbox, ["python", "square.py"], _cases(), CLOSURE)
    return CandidateEvaluationGateV1(CLOSURE, verifier=verifier, require_parent_verification=require)


def test_signed_fabricated_pass_is_rejected_because_parent_compares_output() -> None:
    key = b"child-has-this-key"
    forged = "RESULT " + hmac.new(key, b"PASS", hashlib.sha256).hexdigest() + " PASS\n"
    gate = _gate(_FakeSandbox({"2": forged, "3": forged}))
    assert gate.verify_and_record(CAND_A) == Ok(EvaluationDisposition.REJECTED)


def test_correct_outputs_are_accepted_only_via_parent_record() -> None:
    gate = _gate(_FakeSandbox({"2": "4\n", "3": "9\n"}))
    assert gate.verify_and_record(CAND_A) == Ok(EvaluationDisposition.ACCEPTED)
    assert gate.evaluate_candidate(CAND_A) == Ok(EvaluationDisposition.ACCEPTED)


def test_direct_accept_without_record_and_record_substitution_are_refused() -> None:
    gate = _gate(_FakeSandbox({"2": "4\n", "3": "9\n"}))
    direct = gate.record_verdict(CAND_B, EvaluationDisposition.ACCEPTED)
    assert isinstance(direct, Err) and direct.error.code == "VERIFICATION_REQUIRED"
    assert gate.verify_and_record(CAND_A) == Ok(EvaluationDisposition.ACCEPTED)
    substituted = gate.record_verdict(CAND_B, EvaluationDisposition.ACCEPTED)
    assert isinstance(substituted, Err) and substituted.error.code == "VERIFICATION_REQUIRED"
    assert gate.evaluate_candidate(CAND_B) == Ok(EvaluationDisposition.INCONCLUSIVE)


def test_unobservable_execution_is_a_refusal_not_a_verdict() -> None:
    gate = _gate(_FakeSandbox({"2": "", "3": ""}, outcome=SandboxOutcomeKind.ISOLATION_UNAVAILABLE))
    res = gate.verify_and_record(CAND_A)
    assert isinstance(res, Err) and res.error.code == "VERIFICATION_EXECUTION_REFUSED"


def test_verifier_closure_must_match_frozen_checker_set_and_record_must_bind_candidate() -> None:
    verifier = OutputComparisonVerifier(_FakeSandbox({"2": "4\n", "3": "9\n"}), ["x"], _cases(), "sha256:" + "d" * 64)
    gate = CandidateEvaluationGateV1(CLOSURE, verifier=verifier, require_parent_verification=True)
    res = gate.verify_and_record(CAND_A)
    assert isinstance(res, Err) and res.error.code == "CHECKER_CUSTODY_MISMATCH"

    class _WrongCandidate:
        checker_closure_sha256 = CLOSURE

        def verify(self, candidate_sha256):
            return Ok(VerificationRecord(CAND_B, CLOSURE, "i", "e", "v", EvaluationDisposition.ACCEPTED))

    gate2 = CandidateEvaluationGateV1(CLOSURE, verifier=_WrongCandidate(), require_parent_verification=True)
    res2 = gate2.verify_and_record(CAND_A)
    assert isinstance(res2, Err) and res2.error.code == "VERIFICATION_RECORD_MISMATCH"


def test_legacy_default_still_allows_unverified_accept_and_is_labelled_unauthenticated() -> None:
    gate = CandidateEvaluationGateV1(CLOSURE)
    assert gate.record_verdict(CAND_A, EvaluationDisposition.ACCEPTED) == Ok(None)
    assert SandboxExecutionResult(outcome=SandboxOutcomeKind.COMPLETED).verdict_authenticated is False
