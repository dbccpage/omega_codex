from __future__ import annotations

from dataclasses import dataclass
from ...domain.value_objects.identifier import CausationId, CorrelationId


@dataclass(frozen=True, slots=True)
class CompileProjectionCommand:
    catalog_id: str
    target_format: str
    correlation_id: CorrelationId
    causation_id: CausationId
