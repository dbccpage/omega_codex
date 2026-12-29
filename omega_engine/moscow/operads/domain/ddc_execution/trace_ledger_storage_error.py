from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .operad_domain_error import OperadDomainError


class TraceLedgerStorageError(OperadDomainError):
    """Raised when reading or writing evidence_trace.json fails."""

    def __init__(self, path: str, detail: str) -> None:
        super().__init__("TRACE_LEDGER_ERROR", f"Trace storage at {path!r}: {detail}")
