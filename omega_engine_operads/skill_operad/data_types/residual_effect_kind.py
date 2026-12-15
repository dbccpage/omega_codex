from __future__ import annotations

import json
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Annotated, Any, ClassVar, Dict, List, Literal, Optional, Union

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    StrictBool,
    StrictFloat,
    StrictInt,
    StrictStr,
    field_validator,
    model_validator,
)
from .authority_effect import AuthorityEffect
from .operad_colour import OperadColour

class ResidualEffectKind(str, Enum):
    """Standardized algebraic residual effect classifications."""
    CONTRACTIVE = "contractive"
    EXACT = "exact"
    EXACT_RECEIPT = "exact_receipt"
    PRESERVING = "preserving"
    DIAGNOSTIC = "diagnostic"
    UNKNOWN = "unknown"
    RESIDUAL_UNKNOWN = "residual_unknown"
    EXACT_RATIONAL_CERTIFICATE = "ExactRationalCertificate"

