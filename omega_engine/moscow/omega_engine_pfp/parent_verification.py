"""Parent-side verdict recomputation for sandboxed candidates.

AuthorityEffect: None.

The sandbox child is untrusted, so nothing it prints (including a signed result
line) authorizes acceptance. This verifier launches the candidate once per case
with parent-chosen arguments and compares the captured stdout bytes with an
expected value the parent computed itself. It alone derives the disposition.

Scope: a record shows that the identified candidate artifact matched the
frozen, parent-computed expectations on the listed cases in the observed runs.
It does not show general correctness, harmlessness, or resistance to other
inputs, and it does not protect against a compromised parent or kernel escape.
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Protocol

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_pfp.domain.ports.process_sandbox import ProcessSandboxPort, SandboxOutcomeKind
from omega_engine_pfp.gate import EvaluationDisposition


def _sha(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


@dataclass(frozen=True)
class VerificationCase:
    """One parent-chosen invocation and the stdout the parent expects for it."""

    argv_suffix: tuple[str, ...]
    expected_stdout: str


@dataclass(frozen=True)
class VerificationRecord:
    candidate_sha256: str
    checker_closure_sha256: str
    inputs_sha256: str
    expected_sha256: str
    evidence_sha256: str
    disposition: EvaluationDisposition
    authority_effect: str = "None"


class ParentVerifier(Protocol):
    checker_closure_sha256: str

    def verify(self, candidate_sha256: str) -> Result[VerificationRecord, Refusal]: ...


_EXECUTION_REFUSALS = frozenset(
    {
        SandboxOutcomeKind.LAUNCH_REFUSED,
        SandboxOutcomeKind.ISOLATION_UNAVAILABLE,
        SandboxOutcomeKind.TAMPERED_RESULT_REFUSED,
    }
)


class OutputComparisonVerifier:
    """Run the candidate per case and compare stdout with parent-computed expectations."""

    def __init__(
        self,
        sandbox: ProcessSandboxPort,
        command: Sequence[str],
        cases: Sequence[VerificationCase],
        checker_closure_sha256: str,
        *,
        timeout_ms: int = 5000,
    ) -> None:
        self._sandbox = sandbox
        self._command = tuple(command)
        self._cases = tuple(cases)
        self.checker_closure_sha256 = checker_closure_sha256
        self._timeout_ms = timeout_ms

    def verify(self, candidate_sha256: str) -> Result[VerificationRecord, Refusal]:
        if not self._cases:
            return Err(Refusal(code="VERIFICATION_PLAN_EMPTY", message="no verification cases", locus="OutputComparisonVerifier"))
        observations: list[dict[str, object]] = []
        accepted = True
        for case in self._cases:
            result = self._sandbox.execute([*self._command, *case.argv_suffix], timeout_ms=self._timeout_ms)
            if result.outcome in _EXECUTION_REFUSALS:
                return Err(
                    Refusal(
                        code="VERIFICATION_EXECUTION_REFUSED",
                        message=f"sandbox could not observe the candidate: {result.outcome.value}",
                        locus="OutputComparisonVerifier.verify",
                    )
                )
            stdout = result.stdout.encode("utf-8")
            matched = (
                result.outcome == SandboxOutcomeKind.COMPLETED
                and result.exit_code == 0
                and stdout == case.expected_stdout.encode("utf-8")
            )
            accepted = accepted and matched
            observations.append(
                {
                    "argv": list(case.argv_suffix),
                    "outcome": result.outcome.value,
                    "exit_code": result.exit_code,
                    "stdout_sha256": _sha(stdout),
                    "stderr_sha256": _sha(result.stderr.encode("utf-8")),
                    "matched": matched,
                }
            )
        canon = lambda obj: json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")  # noqa: E731
        return Ok(
            VerificationRecord(
                candidate_sha256=candidate_sha256,
                checker_closure_sha256=self.checker_closure_sha256,
                inputs_sha256=_sha(canon([list(c.argv_suffix) for c in self._cases])),
                expected_sha256=_sha(canon([c.expected_stdout for c in self._cases])),
                evidence_sha256=_sha(canon(observations)),
                disposition=EvaluationDisposition.ACCEPTED if accepted else EvaluationDisposition.REJECTED,
            )
        )


__all__ = ["OutputComparisonVerifier", "ParentVerifier", "VerificationCase", "VerificationRecord"]
