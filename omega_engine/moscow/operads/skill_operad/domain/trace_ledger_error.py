from omega_engine.moscow.operads.domain.domain_error import DomainError


class TraceLedgerError(DomainError, RuntimeError):
    """A diagnostic ledger failure; it cannot stand in for mirrored trace evidence."""

    def __init__(self, message: str) -> None:
        self.code = "DIAGNOSTIC_TRACE_REFUSED"
        super().__init__(message)
