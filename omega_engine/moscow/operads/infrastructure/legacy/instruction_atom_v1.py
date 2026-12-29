from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import PurePosixPath
from types import MappingProxyType
from typing import Any
from omega_engine.moscow.operads.domain.value_objects.authority import AuthorityEffect
from .models_support import (
    ADMITTED_COLOURS,
    ADMITTED_RESIDUAL,
    DECLARATION_COMPATIBILITY_DEFAULTED,
    DECLARATION_STATUSES,
    DECLARATION_STRICT_EXPLICIT,
    DIGEST_PATTERN,
    NAME_PATTERN,
    _validate_authority_none,
    _validate_digest,
    _validate_name,
    normalize_estate_path,
)


@dataclass(frozen=True)
class InstructionAtomV1:
    """Atomic instruction line or block extracted from a markdown skill or agent spec."""

    atom_id: str
    section: str
    content: str
    ordinal: int
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_name(self.atom_id, "InstructionAtomV1.atom_id")
        if type(self.section) is not str:
            raise TypeError("section must be a str")
        if type(self.content) is not str:
            raise TypeError("content must be a str")
        if type(self.ordinal) is not int or self.ordinal < 0:
            raise ValueError("ordinal must be a non-negative int")
        _validate_authority_none(self.authority_effect, "InstructionAtomV1")

    def to_dict(self) -> dict[str, Any]:
        return {
            "atom_id": self.atom_id,
            "section": self.section,
            "content": self.content,
            "ordinal": self.ordinal,
            "authority_effect": self.authority_effect,
        }
