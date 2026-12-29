from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field
from .formula_type import FormulaType
from .location_anchor import LocationAnchor
from .pdf_location_anchor import PdfLocationAnchor


class MathFormulaEntry(BaseModel):
    """Exhaustive typing of a single mathematical formula."""

    model_config = ConfigDict(frozen=True)
    uuid: UUID = Field(description="Deterministic UUIDv5 of the formula")
    formula_type: FormulaType = Field(description="Inline, display, or environment")
    raw_latex: str = Field(description="Verbatim LaTeX source string")
    normalized_latex: str = Field(description="Whitespace and delimiter normalized LaTeX")
    sha256_raw: str = Field(description="SHA-256 hex digest of raw_latex")
    sha256_normalized: str = Field(description="SHA-256 hex digest of normalized_latex")
    md_location: Optional[LocationAnchor] = Field(default=None, description="Anchor in Markdown")
    tex_location: Optional[LocationAnchor] = Field(default=None, description="Anchor in TeX")
    pdf_location: Optional[PdfLocationAnchor] = Field(default=None, description="Anchor in PDF")
    ast_symbols: List[str] = Field(
        default_factory=list, description="Extracted mathematical operators/symbols"
    )
    surrounding_prose_context: str = Field(
        default="", description="Surrounding sentence or paragraph"
    )
    code_bindings: List[str] = Field(
        default_factory=list, description="Python implementation anchors in code/"
    )
    lean_bindings: List[str] = Field(
        default_factory=list, description="Lean 4 proof anchors in lean4/"
    )
