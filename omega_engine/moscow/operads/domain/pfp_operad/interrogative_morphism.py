from __future__ import annotations
from dataclasses import dataclass
from typing import Any, Mapping, Sequence, Tuple
from .errors import OperadRoleViolationError, ProhibitedRepairError
from .finding import Finding
from .polarity import Polarity

@dataclass(frozen=True)
class InterrogativeMorphism:
    """Interrogative morphism (O^-) mapping candidates to findings.

    Enforces Law 4 (Detection-Repair Orthogonality): Strictly forbidden from
    returning patches. Calling emit_patch or attempting to return a patch raises
    ProhibitedRepairError.
    """

    name: str
    input_types: Tuple[str, ...]
    output_type: str
    polarity: Polarity = Polarity.INTERROGATIVE

    def __post_init__(self) -> None:
        if self.polarity is not Polarity.INTERROGATIVE:
            raise OperadRoleViolationError(
                f"InterrogativeMorphism {self.name} declared invalid polarity {self.polarity}"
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

    def interrogate(
        self, candidate: Any, context: Mapping[str, Any] | None = None
    ) -> Sequence[Finding]:
        """Examine candidate and emit findings or unmet obligations."""
        findings: list[Finding] = []
        if isinstance(candidate, dict):
            # Check for defect markers or prohibited fields
            if candidate.get("has_defect", False):
                findings.append(
                    Finding(
                        finding_id=f"{self.name}-finding-01",
                        description=str(candidate.get("defect_reason", "Defect identified")),
                        severity="OBSTRUCTION",
                    )
                )
            if "patch" in candidate or "diff" in candidate:
                raise ProhibitedRepairError(
                    f"Interrogative morphism {self.name} intercepted patch payload; "
                    "O^- is strictly forbidden from handling or generating repair patches"
                )
        return tuple(findings)

    def emit_patch(self, *args: Any, **kwargs: Any) -> Any:
        """Strictly prohibited: O^- cannot emit repair patches."""
        raise ProhibitedRepairError(
            f"Interrogative morphism {self.name} attempted to emit a patch; "
            "Law 4 strictly forbids O^- from emitting patches"
        )

