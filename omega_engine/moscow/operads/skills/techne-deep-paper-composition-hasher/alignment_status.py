from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field


class AlignmentStatus(str, Enum):
    """Cross-format alignment classification."""

    EXACT_MATCH = "exact_match"
    NORMALIZED_MATCH = "normalized_match"
    EQUIVALENT_NOTATION = "equivalent_notation"
    UNMATCHED = "unmatched"
    DRIFT_DETECTED = "drift_detected"
