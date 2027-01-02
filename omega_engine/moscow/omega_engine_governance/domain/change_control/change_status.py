from __future__ import annotations

from enum import Enum


class ChangeStatus(str, Enum):
    """Lifecycle status of a change proposal."""

    PROPOSED = "PROPOSED"
    REVIEWED = "REVIEWED"
    STAGED = "STAGED"
    PROMOTED = "PROMOTED"
    REFUSED = "REFUSED"
