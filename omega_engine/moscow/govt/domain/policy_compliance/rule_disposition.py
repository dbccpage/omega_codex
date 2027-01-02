from __future__ import annotations

from enum import Enum


class RuleDisposition(str, Enum):
    """Evaluation result for an individual governance rule."""

    COMPLIANT = "COMPLIANT"
    NON_COMPLIANT = "NON_COMPLIANT"
    DEVIATION_REQUESTED = "DEVIATION_REQUESTED"
    EXEMPT = "EXEMPT"
