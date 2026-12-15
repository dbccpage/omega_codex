from __future__ import annotations

import re
from dataclasses import dataclass, fields
from ..value_objects.identifier import OperationId
from .typed_workflow_support import _DIGEST, _ID, _collection, _identifier, _slot
from ._exact_value import _ExactValue


@dataclass(frozen=True, slots=True, eq=False)
class WorkflowInputV1(_ExactValue):
    node_id: str
    slot: int

    def __post_init__(self) -> None:
        _identifier(self.node_id)
        _slot(self.slot)
