"""Deviation Record Aggregate Root.

AuthorityEffect: None.
"""

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.entities.aggregate_root import AggregateRoot
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp
from .compensating_control import CompensatingControl
from .rule_disposition import RuleDisposition


@dataclass(slots=True, eq=False)
class DeviationRecord(AggregateRoot[Identifier]):
    """Aggregate root tracking authorized deviations and compensating controls."""

    rule_id: Identifier = Identifier("GENERIC_RULE")
    justification: str = ""
    adopter: str = ""
    disposition: RuleDisposition = RuleDisposition.DEVIATION_REQUESTED
    expires_at: UtcTimestamp | None = None
    controls: tuple[CompensatingControl, ...] = ()

    def validate_currency(self, current_time: UtcTimestamp) -> bool:
        if self.expires_at is not None and self.expires_at.is_expired_at(current_time):
            raise DomainInvariantError("DEVIATION_EXPIRED", f"Deviation expired at {self.expires_at}")
        return True
