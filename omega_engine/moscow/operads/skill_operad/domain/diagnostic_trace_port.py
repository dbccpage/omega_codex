"""Owned output port for diagnostic arrays, distinct from mirrored reports."""

from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .diagnostic_trace_error import DiagnosticTraceError
from .evidence import DiagnosticObservation


class DiagnosticTracePort(Protocol):
    def record(self, observation: DiagnosticObservation) -> Result[None, DiagnosticTraceError]: ...
