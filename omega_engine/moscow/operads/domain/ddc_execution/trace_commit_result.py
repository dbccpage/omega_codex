from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from .trace_commit_status import TraceCommitStatus
from .value_objects import EvidenceTraceReport


@dataclass(frozen=True)
class TraceCommitResult:
    """Explicit result of an append operation distinguishing success from pending/failed commits."""

    status: TraceCommitStatus
    report: Optional[EvidenceTraceReport] = None
    message: str = ""

    @property
    def is_committed(self) -> bool:
        return self.status == TraceCommitStatus.COMMITTED and self.report is not None
