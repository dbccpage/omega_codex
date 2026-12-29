from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field
from .format_cross_check import FormatCrossCheck
from .math_formula_entry import MathFormulaEntry
from .prose_claim_entry import ProseClaimEntry


class PaperCompositionManifest(BaseModel):
    """Top-level typed catalog of the paper's mathematical and prose composition."""

    manifest_version: str = Field(default="1.0.0", description="Schema version")
    paper_id: str = Field(description="Canonical paper ID, e.g. 'PO-000'")
    paper_title: str = Field(description="Title of monograph")
    manuscript_version: str = Field(description="Monograph version string")
    timestamp_utc: str = Field(description="Timestamp of manifest generation")
    total_formulas_extracted: int = Field(ge=0, description="Total inline and display formulas")
    total_claims_extracted: int = Field(ge=0, description="Total formal claims")
    total_lines_hashed: int = Field(ge=0, description="Total Markdown lines hashed")
    formulas: Dict[str, MathFormulaEntry] = Field(
        default_factory=dict, description="Math formulas keyed by UUID"
    )
    claims: Dict[str, ProseClaimEntry] = Field(
        default_factory=dict, description="Prose claims keyed by UUID"
    )
    cross_format_checks: List[FormatCrossCheck] = Field(
        default_factory=list, description="Alignment receipts"
    )
    code_binding_coverage: float = Field(
        ge=0.0, le=1.0, description="Fraction of formulas bound to code"
    )
    lean_binding_coverage: float = Field(
        ge=0.0, le=1.0, description="Fraction of claims bound to Lean 4"
    )
    hygiene_clean_status: bool = Field(description="True if zero forbidden words detected")
    hygiene_warnings: List[str] = Field(
        default_factory=list, description="List of hygiene warnings"
    )
    dialect_warnings: List[str] = Field(
        default_factory=list, description="Detected in-house jargon or over-guarded boilerplate"
    )
    identity_checks: Dict[str, Any] = Field(
        default_factory=dict, description="Cross-file author, date, and version consistency checks"
    )
