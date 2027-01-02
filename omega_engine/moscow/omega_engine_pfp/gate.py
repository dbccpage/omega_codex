"""Candidate evaluation gate and kinetic proofreading discipline for Symbol Game.

Enforces F-BIO-02: A candidate digest marked REJECTED cannot be re-evaluated
by the same frozen checker set in the same generation (STAGE_REENTRY_REFUSED).
Only INCONCLUSIVE may retry within the declared budget.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Sequence
from enum import Enum
from pathlib import Path
from typing import TYPE_CHECKING

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

if TYPE_CHECKING:
    from omega_engine_pfp.parent_verification import ParentVerifier, VerificationRecord

CHECKER_CLOSURE_FILES: tuple[str, ...] = (
    "omega_engine_pfp/gate.py",
    "omega_engine_pfp/functional_boundary.py",
    "omega_engine_pfp/ffi.py",
    "omega_engine_pfp/domain/pfp_ingress.py",
    "omega_engine_pfp/parent_verification.py",
)


class CheckerClosureIncompleteError(ValueError):
    """A required checker-closure file is missing or the closure is empty."""


def compute_checker_closure_digest(
    closure_paths: Sequence[Path | str] | None = None,
    repo_root: Path | None = None,
) -> str:
    """Compute deterministic Merkle SHA-256 digest over runtime checker files.

    Raises ``CheckerClosureIncompleteError`` when the closure is empty or any
    required file is missing: a digest over partial coverage must not look valid.
    """
    if repo_root is None:
        repo_root = Path(__file__).resolve().parents[1]

    paths_to_hash: list[tuple[str, Path]] = []
    if closure_paths is None:
        for rel in CHECKER_CLOSURE_FILES:
            p = repo_root / rel
            if not p.is_file():
                raise CheckerClosureIncompleteError(f"required checker file missing: {rel}")
            paths_to_hash.append((rel.replace("\\", "/"), p))
    else:
        for item in closure_paths:
            p = Path(item)
            if not p.is_absolute():
                p = repo_root / p
            rel = p.resolve().relative_to(repo_root.resolve()).as_posix()
            if not p.is_file():
                raise CheckerClosureIncompleteError(f"required checker file missing: {rel}")
            paths_to_hash.append((rel, p))

    if not paths_to_hash:
        raise CheckerClosureIncompleteError("checker closure is empty")

    paths_to_hash.sort(key=lambda x: x[0])
    lines: list[str] = []
    for rel_path, file_path in paths_to_hash:
        file_sha = hashlib.sha256(file_path.read_bytes()).hexdigest()
        lines.append(f"{rel_path}:{file_sha}\n")

    merkle_bytes = "".join(lines).encode("utf-8")
    return f"sha256:{hashlib.sha256(merkle_bytes).hexdigest()}"


class EvaluationDisposition(str, Enum):
    ACCEPTED = "ACCEPTED"
    REJECTED = "REJECTED"
    INCONCLUSIVE = "INCONCLUSIVE"


class CandidateEvaluationGateV1:
    def __init__(
        self,
        frozen_checker_set_id: str,
        closure_paths: Sequence[Path | str] | None = None,
        verify_custody: bool = False,
        persistence_path: Path | str | None = None,
        verifier: ParentVerifier | None = None,
        require_parent_verification: bool = False,
    ) -> None:
        """``require_parent_verification=True`` makes ACCEPTED reachable only through
        :meth:`verify_and_record`. The default keeps the legacy path, where a caller
        may record ACCEPTED without parent-side evidence; that path does not
        authenticate any verdict.
        """
        self.frozen_checker_set_id = frozen_checker_set_id
        self._verifier = verifier
        self._require_parent_verification = require_parent_verification
        self._records: dict[str, VerificationRecord] = {}
        self._history: dict[str, EvaluationDisposition] = {}
        self._persistence_path = Path(persistence_path) if persistence_path else None
        self._custody_refusal: Refusal | None = None

        if self._persistence_path and self._persistence_path.is_file():
            self._load_history()

        if verify_custody or closure_paths is not None:
            try:
                expected = compute_checker_closure_digest(closure_paths)
            except CheckerClosureIncompleteError as exc:
                expected = None
                self._custody_refusal = Refusal(
                    code="CHECKER_CLOSURE_INCOMPLETE",
                    message=f"CHECKER_CLOSURE_INCOMPLETE: {exc}",
                    locus="CandidateEvaluationGateV1.__init__",
                )
            if expected is not None and self.frozen_checker_set_id != expected:
                self._custody_refusal = Refusal(
                    code="CHECKER_CUSTODY_MISMATCH",
                    message=(
                        f"CHECKER_CUSTODY_MISMATCH: declared {self.frozen_checker_set_id} "
                        f"does not match computed {expected}"
                    ),
                    locus="CandidateEvaluationGateV1.__init__",
                )

    def _load_history(self) -> None:
        if not self._persistence_path or not self._persistence_path.exists():
            return
        data = json.loads(self._persistence_path.read_text(encoding="utf-8"))
        for k, v in data.items():
            self._history[k] = EvaluationDisposition(v)

    def _save_history(self) -> None:
        if not self._persistence_path:
            return
        payload = {k: v.value for k, v in self._history.items()}
        self._persistence_path.parent.mkdir(parents=True, exist_ok=True)
        self._persistence_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")

    def record_verdict(
        self, candidate_digest: str, disposition: EvaluationDisposition
    ) -> Result[None, Refusal]:
        if self._custody_refusal is not None:
            return Err(self._custody_refusal)
        if (
            self._require_parent_verification
            and disposition == EvaluationDisposition.ACCEPTED
            and not self._has_matching_acceptance_record(candidate_digest)
        ):
            return Err(
                Refusal(
                    code="VERIFICATION_REQUIRED",
                    message=f"VERIFICATION_REQUIRED: no gate-owned parent verification record for {candidate_digest}",
                    locus="CandidateEvaluationGateV1.record_verdict",
                )
            )
        prior = self._history.get(candidate_digest)
        # Monotone host refusal: once REJECTED, cannot transition to non-REJECTED
        if prior == EvaluationDisposition.REJECTED and disposition != EvaluationDisposition.REJECTED:
            return Err(
                Refusal(
                    code="STAGE_REENTRY_REFUSED",
                    message=(
                        f"STAGE_REENTRY_REFUSED: Candidate {candidate_digest} is permanently "
                        f"REJECTED and cannot transition to {disposition.value}"
                    ),
                    locus="CandidateEvaluationGateV1.record_verdict",
                )
            )
        self._history[candidate_digest] = disposition
        self._save_history()
        return Ok(None)

    def _has_matching_acceptance_record(self, candidate_digest: str) -> bool:
        record = self._records.get(candidate_digest)
        return (
            record is not None
            and record.disposition == EvaluationDisposition.ACCEPTED
            and record.candidate_sha256 == candidate_digest
            and record.checker_closure_sha256 == self.frozen_checker_set_id
        )

    def verify_and_record(self, candidate_digest: str) -> Result[EvaluationDisposition, Refusal]:
        """Recompute the verdict in the parent and record it; the child asserts nothing."""
        if self._custody_refusal is not None:
            return Err(self._custody_refusal)
        if self._verifier is None:
            return Err(
                Refusal(
                    code="VERIFICATION_REQUIRED",
                    message="VERIFICATION_REQUIRED: no parent verifier is configured",
                    locus="CandidateEvaluationGateV1.verify_and_record",
                )
            )
        if self._verifier.checker_closure_sha256 != self.frozen_checker_set_id:
            return Err(
                Refusal(
                    code="CHECKER_CUSTODY_MISMATCH",
                    message="CHECKER_CUSTODY_MISMATCH: verifier closure differs from the frozen checker set",
                    locus="CandidateEvaluationGateV1.verify_and_record",
                )
            )
        if self._history.get(candidate_digest) == EvaluationDisposition.REJECTED:
            return self.evaluate_candidate(candidate_digest)
        produced = self._verifier.verify(candidate_digest)
        if isinstance(produced, Err):
            return produced
        record = produced.value
        if record.candidate_sha256 != candidate_digest:
            return Err(
                Refusal(
                    code="VERIFICATION_RECORD_MISMATCH",
                    message="VERIFICATION_RECORD_MISMATCH: record is bound to a different candidate",
                    locus="CandidateEvaluationGateV1.verify_and_record",
                )
            )
        self._records[candidate_digest] = record
        recorded = self.record_verdict(candidate_digest, record.disposition)
        if isinstance(recorded, Err):
            return recorded
        return Ok(record.disposition)

    def evaluate_candidate(
        self, candidate_digest: str
    ) -> Result[EvaluationDisposition, Refusal]:
        if self._custody_refusal is not None:
            return Err(self._custody_refusal)

        prior_verdict = self._history.get(candidate_digest)
        if prior_verdict == EvaluationDisposition.REJECTED:
            return Err(
                Refusal(
                    code="STAGE_REENTRY_REFUSED",
                    message=(
                        f"STAGE_REENTRY_REFUSED: Candidate {candidate_digest} was marked REJECTED "
                        f"by frozen checker set {self.frozen_checker_set_id} and cannot be re-evaluated"
                    ),
                    locus="CandidateEvaluationGateV1.evaluate_candidate",
                    details=(
                        ("candidate_digest", candidate_digest),
                        ("frozen_checker_set_id", self.frozen_checker_set_id),
                    ),
                )
            )
        if (
            self._require_parent_verification
            and prior_verdict == EvaluationDisposition.ACCEPTED
            and not self._has_matching_acceptance_record(candidate_digest)
        ):
            return Ok(EvaluationDisposition.INCONCLUSIVE)
        return Ok(prior_verdict or EvaluationDisposition.INCONCLUSIVE)


__all__ = [
    "CHECKER_CLOSURE_FILES",
    "CandidateEvaluationGateV1",
    "EvaluationDisposition",
    "CheckerClosureIncompleteError",
    "compute_checker_closure_digest",
]
