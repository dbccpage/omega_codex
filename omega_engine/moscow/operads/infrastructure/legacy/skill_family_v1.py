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
class SkillFamilyV1:
    """Categorical classification family for skills."""

    family_id: str
    description: str
    prefix: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_name(self.family_id, "SkillFamilyV1.family_id")
        if type(self.description) is not str:
            raise TypeError("description must be a str")
        if type(self.prefix) is not str:
            raise TypeError("prefix must be a str")
        _validate_authority_none(self.authority_effect, "SkillFamilyV1")
