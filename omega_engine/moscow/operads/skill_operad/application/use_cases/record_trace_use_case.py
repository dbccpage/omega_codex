"""Orchestrate diagnostic observations through an injected persistence port."""

from omega_engine_operations.domain.rop.result import Result
from ...domain.diagnostic_trace_error import DiagnosticTraceError
from ...domain.diagnostic_trace_port import DiagnosticTracePort
from ...domain.evidence import DiagnosticObservation


class RecordTraceUseCase:
    def __init__(self, storage: DiagnosticTracePort) -> None:
        self.storage = storage

    def record(self, observation: DiagnosticObservation) -> Result[None, DiagnosticTraceError]:
        return self.storage.record(observation)
