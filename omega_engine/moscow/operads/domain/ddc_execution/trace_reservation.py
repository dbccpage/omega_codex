"""A reservation may return an existing outcome, but only a fresh one has a grant."""

from dataclasses import dataclass
from .execution_grant_port import ExecutionGrantPort
from .trace_status import TraceStatus


@dataclass(frozen=True)
class TraceReservation:
    status: TraceStatus
    grant: ExecutionGrantPort | None = None
