"""Typed trace lifecycle refusal; it conveys no execution authority."""

from .operad_domain_error import OperadDomainError


class TraceError(OperadDomainError):
    def __init__(self, code: str, detail: str) -> None:
        super().__init__(code, detail)
        self.message = detail
        self.locus = "ddc_execution.trace"
