from __future__ import annotations

from dataclasses import asdict
from typing import Annotated, Literal
from pydantic import Field, model_validator
from ..domain.anti_skills.json_wire import loads_strict_json
from ..domain.entities.typed_workflow import (
    TypedWorkflowV1,
    WorkflowBindingV1,
    WorkflowInputV1,
    WorkflowNodeV1,
)
from .typed_capabilities_v1 import Identifier, StrictWire, canonical_bytes
from .typed_workflow_v1_support import Digest, Slot, canonical_workflow_bytes, parse_typed_workflow


class WorkflowBindingWireV1(StrictWire):
    source_node_id: Identifier
    target_node_id: Identifier
    target_slot: Slot

    def to_domain(self) -> WorkflowBindingV1:
        return WorkflowBindingV1(**self.model_dump())
