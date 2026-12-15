from __future__ import annotations

"""Pydantic v2 data models for typing mathematical formulas and prose claims across paper formats."""
from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field
from .formula_type import FormulaType
from .claim_type import ClaimType
from .alignment_status import AlignmentStatus
from .location_anchor import LocationAnchor
from .pdf_location_anchor import PdfLocationAnchor
from .math_formula_entry import MathFormulaEntry
from .prose_claim_entry import ProseClaimEntry
from .prose_line_entry import ProseLineEntry
from .format_cross_check import FormatCrossCheck
from .paper_composition_manifest import PaperCompositionManifest
