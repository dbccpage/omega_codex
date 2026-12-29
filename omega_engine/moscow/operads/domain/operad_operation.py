from __future__ import annotations

from dataclasses import dataclass

from .planar_substitution_support import (
    ADMITTED_PORT_COLOURS,
)
from .planar_substitution_support import (
    OPERAD_COLOURS as OPERAD_COLOURS,
)
from .planar_substitution_support import (
    admissible_substitutions as admissible_substitutions,
)
from .planar_substitution_support import (
    associativity_witness as associativity_witness,
)
from .planar_substitution_support import (
    is_admissible as is_admissible,
)
from .planar_substitution_support import (
    substitute as substitute,
)


@dataclass(frozen=True, slots=True)
class OperadOperation:
    """One operation: the colours it consumes, and the colour it produces."""

    name: str
    source_colours: tuple[str, ...]
    target_colour: str
    holds_on: tuple[str, ...] = ()
    supplies_terms: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        from .substitution_error import SubstitutionError

        if type(self.name) is not str or not self.name:
            raise SubstitutionError("BAD_NAME", "name must be a nonempty string")
        if type(self.source_colours) is not tuple:
            raise SubstitutionError("BAD_SOURCES", "source_colours must be an exact tuple")
        unknown = sorted(set(self.source_colours) - ADMITTED_PORT_COLOURS)
        if unknown:
            raise SubstitutionError(
                "UNKNOWN_COLOUR",
                f"{self.name} declares source colours outside the closed vocabulary: {unknown}",
            )
        if self.target_colour not in ADMITTED_PORT_COLOURS:
            raise SubstitutionError(
                "UNKNOWN_COLOUR",
                f"{self.name} declares target colour {self.target_colour!r}, which is outside the closed vocabulary",
            )
        if type(self.holds_on) is not tuple or any(
            type(t) is not str or not t.strip() for t in self.holds_on
        ):
            raise SubstitutionError("BAD_TERMS", "holds_on must be a tuple of nonempty strings")
        if type(self.supplies_terms) is not tuple or any(
            type(t) is not str or not t.strip() for t in self.supplies_terms
        ):
            raise SubstitutionError("BAD_TERMS", "supplies_terms must be a tuple of nonempty strings")

    def to_receipt(self, receipt_id: str) -> dict[str, object]:
        """Build an AuthorityEffect: None receipt payload carrying holds_on and supplies_terms."""
        return {
            "receipt_id": receipt_id,
            "operation": self.name,
            "source_colours": list(self.source_colours),
            "target_colour": self.target_colour,
            "holds_on": list(self.holds_on),
            "supplies_terms": list(self.supplies_terms),
            "authority_effect": "None",
        }

    @property
    def arity(self) -> int:
        """Derived, never declared separately.

        An operation whose arity is a field can disagree with its own source
        list -- the defect sprint 006 found in the fibration table, where a row
        declared 7 beside eight names. Here the two cannot disagree because
        there is only one of them.
        """
        return len(self.source_colours)
