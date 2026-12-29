from __future__ import annotations

from dataclasses import dataclass
from .value_objects import EvidenceTraceReport, ExecutionRunRecord, OperadOperation


@dataclass(frozen=True)
class ExecutionOutcome:
    record: ExecutionRunRecord
    trace: EvidenceTraceReport
