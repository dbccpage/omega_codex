from __future__ import annotations
from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from .planar_substitution_support import (
    OPERAD_COLOURS,
    admissible_substitutions,
    associativity_witness,
    is_admissible,
    substitute,
)


class SubstitutionError(DomainError, RuntimeError):
    """A typed refusal naming why a substitution is inadmissible."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
