"""An unsuccessful apply retains all completed and partial outcomes."""

from ..domain_error import DomainError


class GovernanceApplyError(DomainError):
    def __init__(self, code: str, message: str, *, partial_receipt: dict | None = None) -> None:
        super().__init__(code, message)
        self.partial_receipt = partial_receipt
