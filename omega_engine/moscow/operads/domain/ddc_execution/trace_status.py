"""Durable operation status, independent of a currently installed evaluator."""

from dataclasses import dataclass
from .evidence_trace_report import EvidenceTraceReport
from .execution_run_record import ExecutionRunRecord
from .trace_error import TraceError


@dataclass(frozen=True)
class TraceStatus:
    state: str
    trace_id: str
    operation_id: str | None
    report_digest: str | None
    request_digest: str | None = None
    report: EvidenceTraceReport | None = None
    record: ExecutionRunRecord | None = None
    refusal: TraceError | None = None
    control_digest: str | None = None
    run_index: int | None = None
    run_digest: str | None = None
