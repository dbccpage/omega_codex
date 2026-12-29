from __future__ import annotations

from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from typing import Callable, Generic, TypeVar, Union
from .errors_support import E, SKILL_SIGNATURE_REFUSAL_CODES, T, U
from .operad_domain_error import OperadDomainError


class SkillSignatureRefusal(OperadDomainError):
    """A skill whose operad signature was not admitted, typed by cause.

    ``locus`` names the skill file. The message carries the code and locus so a
    caller that only keeps the string still knows which file failed and why.
    """

    def __init__(self, code: str, locus: str, detail: str) -> None:
        if code not in SKILL_SIGNATURE_REFUSAL_CODES:
            raise ValueError(f"unknown skill signature refusal code: {code!r}")
        super().__init__(f"{locus}: [{code}] {detail}")
        self.code = code
        self.locus = locus
        self.detail = detail
