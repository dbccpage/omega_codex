from __future__ import annotations
from dataclasses import dataclass
from typing import Any, Sequence, Tuple
from .candidate_patch import CandidatePatch
from .errors import OperadRoleViolationError, ProhibitedEvaluationError
from .finding import Finding
from .polarity import Polarity

@dataclass(frozen=True)
class RepairMorphism:
    """Corrective repair morphism (O_repair) mapping subjects and findings to patches.

    Enforces Law 3 (Zero Self-Promoted Authority): Strictly forbidden from evaluating
    correctness or issuing admission verdicts. Calling evaluate or issuing verdicts
    raises ProhibitedEvaluationError.
    """

    name: str
    input_types: Tuple[str, ...]
    output_type: str
    polarity: Polarity = Polarity.CORRECTIVE

    def __post_init__(self) -> None:
        if self.polarity is not Polarity.CORRECTIVE:
            raise OperadRoleViolationError(
                f"RepairMorphism {self.name} declared invalid polarity {self.polarity}"
            )
        object.__setattr__(self, "input_types", tuple(self.input_types))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.name == other.name
            and self.input_types == other.input_types
            and self.output_type == other.output_type
            and self.polarity == other.polarity
        )

    @property
    def arity(self) -> int:
        return len(self.input_types)

    def repair(
        self, subject: Any, findings: Sequence[Finding]
    ) -> CandidatePatch:
        """Generate candidate repair patch addressing findings."""
        reasons = "; ".join(f.description for f in findings)
        return CandidatePatch(
            patch_id=f"patch-{self.name}",
            target=str(subject),
            diff=f"--- a/{subject}\n+++ b/{subject}\n# Repaired by {self.name} for: {reasons}",
            rationale=f"Automated remediation of {len(findings)} findings",
        )

    def evaluate(self, *args: Any, **kwargs: Any) -> Any:
        """Strictly prohibited: O_repair cannot evaluate correctness."""
        raise ProhibitedEvaluationError(
            f"Repair morphism {self.name} attempted to evaluate correctness; "
            "Law 3 strictly forbids O_repair from issuing verdicts or evaluations"
        )

    def admit(self, *args: Any, **kwargs: Any) -> Any:
        """Strictly prohibited: O_repair cannot issue admission verdicts."""
        raise ProhibitedEvaluationError(
            f"Repair morphism {self.name} attempted to issue admission decision; "
            "Law 3 strictly forbids O_repair from issuing admission decisions"
        )

