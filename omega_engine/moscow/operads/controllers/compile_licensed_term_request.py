from __future__ import annotations

from pydantic import BaseModel, Field, field_validator
from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    REFUSAL_TEXT_TOO_LARGE,
    check_text_bytes,
)


class CompileLicensedTermRequest(BaseModel):
    agent_id: str = Field(description="Agent identifier")
    term_expr: str = Field(
        description=f"Mathematical term expression; at most {MAX_ADMITTED_TEXT_BYTES} UTF-8 bytes"
    )
    correlation_id: str = Field(default="req-001", description="Correlation ID")
    causation_id: str = Field(default="init", description="Causation ID")

    @field_validator("term_expr")
    @classmethod
    def bound_term_bytes(cls, value: str) -> str:
        check_text_bytes(value, limit=MAX_ADMITTED_TEXT_BYTES, refusal_code=REFUSAL_TEXT_TOO_LARGE)
        return value
