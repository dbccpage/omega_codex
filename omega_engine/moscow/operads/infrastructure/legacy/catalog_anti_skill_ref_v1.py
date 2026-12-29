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
class CatalogAntiSkillRefV1:
    """Reference to an AntiSkill from Prompt Civilization domain."""

    anti_skill_id: str
    failure_code: str
    spec_digest: str
    status: str = "PROPOSED"
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_name(self.anti_skill_id.lower().replace("_", "-"), "anti_skill_id")
        _validate_name(self.failure_code.lower().replace("_", "-"), "failure_code")
        if self.spec_digest:
            _validate_digest(self.spec_digest, "CatalogAntiSkillRefV1.spec_digest")
        _validate_authority_none(self.authority_effect, "CatalogAntiSkillRefV1")

    def to_dict(self) -> dict[str, Any]:
        return {
            "anti_skill_id": self.anti_skill_id,
            "failure_code": self.failure_code,
            "spec_digest": self.spec_digest,
            "status": self.status,
            "authority_effect": self.authority_effect,
        }
