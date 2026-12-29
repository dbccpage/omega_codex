from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .operad_domain_error import OperadDomainError


class ResidualHonestyError(OperadDomainError):
    """Raised when a morphism claims a contractive invariant without the required evidence."""

    def __init__(self, skill_id: str, runs_found: int, runs_required: int) -> None:
        super().__init__(
            "RESIDUAL_HONESTY_VIOLATION",
            f"Skill {skill_id!r} has only {runs_found}/{runs_required} contractive runs; residual must remain 'unknown'",
        )
