"""Typed domain error catalog for Omega Codex Reader ingestion."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class ErrorCode(str, Enum):
    INVALID_REVISION = "INVALID_REVISION"
    DIRTY_WORKTREE_REFUSED = "DIRTY_WORKTREE_REFUSED"
    MISSING_GIT_OBJECT = "MISSING_GIT_OBJECT"
    MALFORMED_SOURCE_DATA = "MALFORMED_SOURCE_DATA"
    PARITY_DRIFT = "PARITY_DRIFT"
    PERSISTENCE_FAILURE = "PERSISTENCE_FAILURE"
    STORAGE_UPLOAD_FAILURE = "STORAGE_UPLOAD_FAILURE"


@dataclass(frozen=True)
class ReaderIngestError:
    code: ErrorCode
    message: str
    context: str = ""

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.code, self.message, self.context) == (
            other.code,
            other.message,
            other.context,
        )
