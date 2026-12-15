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


class WorkflowNodeWireV1(StrictWire):
    node_id: Identifier
    operation_id: Annotated[str, Field(min_length=1, max_length=512)]
    source_digest: Digest
    operation_digest: Digest

    @model_validator(mode="after")
    def declared_operation_identifier(self):
        self.to_domain()
        return self

    def to_domain(self) -> WorkflowNodeV1:
        return WorkflowNodeV1(**self.model_dump())
