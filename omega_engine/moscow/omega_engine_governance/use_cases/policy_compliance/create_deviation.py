"""Application Service: Create Deviation Record.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Sequence

from omega_engine_governance.domain.shared_kernel.result import Err, Ok, Result
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp
from omega_engine_governance.domain.policy_compliance.compensating_control import CompensatingControl
from omega_engine_governance.domain.policy_compliance.deviation_record import DeviationRecord


def create_deviation_record(
    deviation_id: str,
    rule_id: str,
    justification: str,
    adopter: str,
    expires_at: UtcTimestamp | None = None,
    controls: Sequence[CompensatingControl] = (),
) -> Result[DeviationRecord, DomainInvariantError]:
    """Create a validated DeviationRecord aggregate returning Result."""
    try:
        ident = Identifier(deviation_id)
        rule_ident = Identifier(rule_id)
        rec = DeviationRecord(
            id=ident,
            rule_id=rule_ident,
            justification=justification,
            adopter=adopter,
            expires_at=expires_at,
            controls=tuple(controls),
        )
        return Ok(rec)
    except DomainInvariantError as e:
        return Err(e)
