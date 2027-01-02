"""Kinetic Proofreading Delay Engine (U16).

Enforces Hopfield-Ninio kinetic delay: candidate defects must persist across
tau observation steps before triggering permanent quarantine or punitive rollback.
The count is kept here; the persistence rule is decided in Rust
(``omega_epistemic_immune_system::pfp_turn_loop``).

AuthorityEffect: None.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict

from .ports import decide


@dataclass
class KineticProofreader:
    """Delays irreversible immune actions until signal persists over tau steps."""

    required_delay_steps: int = 2
    observations: Dict[str, int] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if not isinstance(self.required_delay_steps, int) or self.required_delay_steps < 1:
            raise ValueError("required_delay_steps must be integer >= 1")

    def _ask(self, operation: str, finding_id: str) -> dict:
        return dict(decide({
            "operation": operation,
            "observed": self.observations.get(finding_id, 0),
            "required_delay_steps": self.required_delay_steps,
        }))

    def record_observation(self, finding_id: str) -> bool:
        """Record an occurrence. Returns True iff the finding has persisted >= required_delay_steps."""
        answer = self._ask("proofread", finding_id)
        self.observations[finding_id] = answer["observed"]
        return bool(answer["confirmed"])

    def dissociate(self, finding_id: str) -> None:
        self.observations.pop(finding_id, None)

    def is_confirmed(self, finding_id: str) -> bool:
        return bool(self._ask("proofread_status", finding_id)["confirmed"])
