"""Owned refusal from the immune-screen outbound port."""

from .domain_error import DomainError


class ImmuneEvidenceRefusal(DomainError, ValueError):
    def __init__(self, code: str, detail: str) -> None:
        self.detail = detail
        super().__init__(code, detail)
