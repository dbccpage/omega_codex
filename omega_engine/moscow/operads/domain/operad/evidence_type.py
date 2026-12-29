from __future__ import annotations

import enum
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Dict, Sequence


class EvidenceType(str, enum.Enum):
    COMPILATION = "compilation"
    BUDGET_AUDIT = "budget_audit"
    ASSOCIATIVITY = "associativity"
    SLICE_VERIFICATION = "slice_verification"
    COCHAIN_OBSTRUCTION = "cochain_obstruction"
