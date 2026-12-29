from __future__ import annotations

from dataclasses import dataclass
from .value_objects import EvidenceTraceReport, ExecutionRunRecord, OperadOperation


@dataclass(frozen=True)
class EvaluationOutcome:
    residual_before: float
    residual_after: float
    output_path: str
    output_sha256: str
    findings_count: int
