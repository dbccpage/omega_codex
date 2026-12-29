from __future__ import annotations

from enum import Enum


class TraceCommitStatus(str, Enum):
    """Explicit persistence status for trace ledger updates."""

    COMMITTED = "COMMITTED"
    PENDING = "PENDING"
    FAILED = "FAILED"
    CORRUPTED = "CORRUPTED"
