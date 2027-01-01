from __future__ import annotations

from enum import Enum


class SessionStatus(str, Enum):
    """Lifecycle status of a council deliberation session."""

    CONVENED = "CONVENED"
    DELIBERATING = "DELIBERATING"
    RESOLVED = "RESOLVED"
    VETOED = "VETOED"
    REJECTED = "REJECTED"
    CLOSED_NO_QUORUM = "CLOSED_NO_QUORUM"
