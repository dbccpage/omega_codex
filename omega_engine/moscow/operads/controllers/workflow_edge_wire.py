from __future__ import annotations

from pydantic import BaseModel, Field, field_validator
from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    REFUSAL_TEXT_TOO_LARGE,
    check_text_bytes,
)


class WorkflowEdgeWire(BaseModel):
    source_node_id: str
    source_output: str
    target_node_id: str
    target_input: str
