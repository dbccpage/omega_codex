from __future__ import annotations

from dataclasses import dataclass
from ...domain.value_objects.identifier import CausationId, CorrelationId


@dataclass(frozen=True, slots=True)
class CompileLicensedTermCommand:
    agent_id: str
    term_expr: str
    correlation_id: CorrelationId
    causation_id: CausationId
