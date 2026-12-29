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
class MetaSkillSpecV1:
    """Higher-arity quotient meta-skill specification."""

    meta_skill_id: str
    name: str
    source_colours: tuple[str, ...]
    target_colour: str
    arity: int
    quotient_signature: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_name(self.meta_skill_id, "MetaSkillSpecV1.meta_skill_id")
        if type(self.name) is not str:
            raise TypeError("name must be a str")
        if not isinstance(self.source_colours, tuple):
            object.__setattr__(self, "source_colours", tuple(self.source_colours))
        _validate_authority_none(self.authority_effect, "MetaSkillSpecV1")
