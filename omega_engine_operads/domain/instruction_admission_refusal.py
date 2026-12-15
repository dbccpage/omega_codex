"""Instruction custody refusal; codes retain their established wire meanings."""

from .domain_error import DomainError


class InstructionAdmissionRefusal(DomainError):
    def __init__(self, code: str) -> None:
        self.code = code
        super().__init__(code)
