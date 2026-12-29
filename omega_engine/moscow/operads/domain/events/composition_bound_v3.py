from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple

from ..errors import DomainInvariantError
from ..value_objects.identifier import (
    OperationId,
)
from .domain_event_v3 import DomainEventV3


@dataclass(frozen=True, slots=True)
class CompositionBoundV3(DomainEventV3):
    composition_id: str = ""
    term_kind: str = "primitive"
    source_operation_ids: Tuple[OperationId, ...] = ()

    def __post_init__(self) -> None:
        DomainEventV3.__post_init__(self)
        if not isinstance(self.composition_id, str) or not self.composition_id.strip():
            raise DomainInvariantError(
                code="INVALID_COMPOSITION_ID",
                message="composition_id must be a non-empty string",
                locus="CompositionBoundV3.__post_init__",
            )
        object.__setattr__(self, "source_operation_ids", tuple(self.source_operation_ids))
