from __future__ import annotations

from pydantic import BaseModel, Field, field_validator
from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    REFUSAL_TEXT_TOO_LARGE,
    check_text_bytes,
)


class CompileProjectionRequest(BaseModel):
    target_format: str = Field(default="operad_v1", description="Target compatibility format")
    correlation_id: str = Field(default="req-001", description="Correlation ID")
    causation_id: str = Field(default="init", description="Causation ID")
