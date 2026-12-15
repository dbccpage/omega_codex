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

Digest = Annotated[str, Field(pattern="^sha256:[0-9a-f]{64}$")]
Slot = Annotated[int, Field(ge=0, lt=128)]


def parse_typed_workflow(raw: bytes) -> TypedWorkflowWireV1:
    from .typed_workflow_wire_v1 import TypedWorkflowWireV1

    if type(raw) is not bytes or not 1 <= len(raw) <= 131072:
        raise ValueError("workflow JSON must be 1..131072 exact bytes")
    try:
        value = loads_strict_json(raw.decode("utf-8"))
        return TypedWorkflowWireV1.model_validate_json(canonical_bytes(value))
    except RecursionError as exc:
        raise ValueError("workflow JSON nesting exceeds the parser limit") from exc


def canonical_workflow_bytes(workflow: TypedWorkflowV1) -> bytes:
    from .typed_workflow_wire_v1 import TypedWorkflowWireV1

    return canonical_bytes(TypedWorkflowWireV1.from_domain(workflow).model_dump(mode="json"))


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .typed_workflow_wire_v1 import TypedWorkflowWireV1
