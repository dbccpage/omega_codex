from __future__ import annotations

from pydantic import BaseModel, Field, field_validator
from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    REFUSAL_TEXT_TOO_LARGE,
    check_text_bytes,
)


class WorkflowNodeWire(BaseModel):
    node_id: str
    operation_id: str
    inputs: list[str] = Field(default_factory=list)
    outputs: list[str] = Field(default_factory=list)
    input_colours: dict[str, str] = Field(default_factory=dict)
    output_colours: dict[str, str] = Field(default_factory=dict)
