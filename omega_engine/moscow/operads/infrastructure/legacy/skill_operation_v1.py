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
class SkillOperationV1:
    """1-morphism atomic operation declaration."""

    operation_id: str
    source_colours: tuple[str, ...]
    target_colour: str
    arity: int
    residual_effect: str = "unknown"
    declaration_status: str = DECLARATION_STRICT_EXPLICIT
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_name(self.operation_id, "SkillOperationV1.operation_id")
        if type(self.arity) is not int or self.arity < 0:
            raise ValueError("arity must be a non-negative int")
        if not isinstance(self.source_colours, tuple):
            object.__setattr__(self, "source_colours", tuple(self.source_colours))
        if any((type(colour) is not str for colour in self.source_colours)):
            raise TypeError("source_colours items must be exact str")
        if type(self.target_colour) is not str:
            raise TypeError("target_colour must be a str")
        unknown = [
            colour
            for colour in (*self.source_colours, self.target_colour)
            if colour not in ADMITTED_COLOURS
        ]
        if unknown:
            raise ValueError(f"unadmitted colour: {unknown[0]}")
        if self.arity != len(self.source_colours):
            raise ValueError("arity must equal len(source_colours)")
        if type(self.residual_effect) is not str or not self.residual_effect:
            raise TypeError("residual_effect must be a nonempty str")
        if self.declaration_status not in DECLARATION_STATUSES:
            raise ValueError("declaration_status is not a closed declaration status")
        if (
            self.declaration_status == DECLARATION_STRICT_EXPLICIT
            and self.residual_effect != ADMITTED_RESIDUAL
        ):
            raise ValueError(
                f"strict residual_effect must be {ADMITTED_RESIDUAL!r}, got {self.residual_effect!r}"
            )
        _validate_authority_none(self.authority_effect, "SkillOperationV1")
