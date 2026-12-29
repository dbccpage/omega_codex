from __future__ import annotations
import hashlib
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any
from .models import (
    DECLARATION_STRICT_EXPLICIT,
    CatalogAntiSkillRefV1,
    EstateCatalogSnapshotV1,
    SkillOperationV1,
)
from .catalog_v2_support import (
    LIFECYCLE_STATES,
    SCHEMA_ESTATE_CATALOG_V2,
    SOURCE_ROLES,
    _authority_none,
    _integer,
    _sha256,
    _text,
    _tuple_text,
    canonical_json_bytes,
)


@dataclass(frozen=True)
class SkillFamilyBindingV1:
    family_id: str
    skill_ids: tuple[str, ...]
    anti_skill_ids: tuple[str, ...] = ()
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _text(self.family_id, "family_id")
        object.__setattr__(self, "skill_ids", _tuple_text(self.skill_ids, "skill_ids"))
        object.__setattr__(
            self, "anti_skill_ids", _tuple_text(self.anti_skill_ids, "anti_skill_ids")
        )
        _authority_none(self.authority_effect)

    def to_dict(self) -> dict[str, Any]:
        return {
            "family_id": self.family_id,
            "skill_ids": list(self.skill_ids),
            "anti_skill_ids": list(self.anti_skill_ids),
            "authority_effect": self.authority_effect,
        }
