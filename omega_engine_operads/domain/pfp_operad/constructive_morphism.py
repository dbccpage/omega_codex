from __future__ import annotations
from dataclasses import dataclass
from typing import Any, Mapping, Tuple
from .errors import OperadRoleViolationError
from .polarity import Polarity

@dataclass(frozen=True)
class ConstructiveMorphism:
    """Constructive morphism (O^+) mapping requirements to candidate artifacts.

    Enforces role purity: cannot act as interrogative or repair morphism.
    """

    name: str
    input_types: Tuple[str, ...]
    output_type: str
    polarity: Polarity = Polarity.CONSTRUCTIVE

    def __post_init__(self) -> None:
        if self.polarity is not Polarity.CONSTRUCTIVE:
            raise OperadRoleViolationError(
                f"ConstructiveMorphism {self.name} declared invalid polarity {self.polarity}"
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

    def propose(self, requirements: Mapping[str, Any]) -> dict[str, Any]:
        """Propose candidate artifact from requirements."""
        return {
            "morphism": self.name,
            "status": "CANDIDATE",
            "output_type": self.output_type,
            "payload": dict(requirements),
        }

