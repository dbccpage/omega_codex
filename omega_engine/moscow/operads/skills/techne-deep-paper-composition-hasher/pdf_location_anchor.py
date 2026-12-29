from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field


class PdfLocationAnchor(BaseModel):
    """Location anchor within compiled PDF."""

    model_config = ConfigDict(frozen=True)
    page_number: int = Field(ge=1, description="1-indexed PDF page")
    char_offset: Optional[int] = Field(
        default=None, ge=0, description="0-indexed character offset on page"
    )
    location_sha256: Optional[str] = Field(
        default=None, description="SHA-256 of page:offset:snippet"
    )
    matched_snippet: str = Field(description="Extracted text snippet from PDF")
    surrounding_context: str = Field(default="", description="Contextual text on the page")
