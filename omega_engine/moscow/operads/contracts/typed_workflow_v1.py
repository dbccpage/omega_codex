from __future__ import annotations

"""Versioned explicit workflow wire over the existing typed capability profile."""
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
from .typed_workflow_v1_support import Digest
from .typed_workflow_v1_support import Slot
from .workflow_node_wire_v1 import WorkflowNodeWireV1
from .workflow_binding_wire_v1 import WorkflowBindingWireV1
from .workflow_input_wire_v1 import WorkflowInputWireV1
from .typed_workflow_wire_v1 import TypedWorkflowWireV1
from .typed_workflow_v1_support import parse_typed_workflow
from .typed_workflow_v1_support import canonical_workflow_bytes
