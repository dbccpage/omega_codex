from __future__ import annotations
from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from typing import Tuple


@dataclass(frozen=True)
class OeopDomainError(DomainError):
    code: str
    message: str
    locus: str = ""
    details: Tuple[Tuple[str, str], ...] = ()

    def __str__(self) -> str:
        return (
            f"[{self.code}] {self.message}"
            if not self.locus
            else f"[{self.code} @ {self.locus}] {self.message}"
        )
