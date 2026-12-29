from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field


class ProseLineEntry(BaseModel):
    """Hashed line of prose for complete line-by-line custody."""

    model_config = ConfigDict(frozen=True)
    uuid: UUID = Field(description="Deterministic UUIDv5 of the prose line")
    line_number_md: int = Field(ge=1, description="Markdown line number")
    section_header: str = Field(default="", description="Enclosing section header")
    raw_line: str = Field(description="Verbatim line text")
    sha256: str = Field(description="SHA-256 hex digest of line")
    is_claim_boundary: bool = Field(
        default=False, description="Whether this line opens/closes a formal claim"
    )
