from __future__ import annotations

from enum import Enum


class ResidualEffect(str, Enum):
    """Declared residual behavior of an operad morphism."""

    UNKNOWN = "unknown"
    CONTRACTIVE = "contractive"
    NEUTRAL = "neutral"
    DILATIVE = "dilative"
