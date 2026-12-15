from __future__ import annotations

from enum import Enum


class MorphismExecutionStatus(str, Enum):
    """Execution outcome status of a morphism application."""

    SUCCESS = "SUCCESS"
    CONTRACTIVE_PASS = "CONTRACTIVE_PASS"
    NEUTRAL_PASS = "NEUTRAL_PASS"
    REFUSED = "REFUSED"
    FAILED = "FAILED"
