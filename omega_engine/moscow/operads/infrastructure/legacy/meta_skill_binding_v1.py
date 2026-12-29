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
class MetaSkillBindingV1:
    meta_skill_id: str
    selectable_operation_ids: tuple[str, ...]
    path2_evidence_refs: tuple[str, ...] = ()
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _text(self.meta_skill_id, "meta_skill_id")
        object.__setattr__(
            self,
            "selectable_operation_ids",
            _tuple_text(self.selectable_operation_ids, "selectable_operation_ids"),
        )
        refs = _tuple_text(self.path2_evidence_refs, "path2_evidence_refs")
        for ref in refs:
            _sha256(ref, "path2_evidence_ref")
        object.__setattr__(self, "path2_evidence_refs", refs)
        _authority_none(self.authority_effect)

    def to_dict(self) -> dict[str, Any]:
        return {
            "meta_skill_id": self.meta_skill_id,
            "selectable_operation_ids": list(self.selectable_operation_ids),
            "path2_evidence_refs": list(self.path2_evidence_refs),
            "authority_effect": self.authority_effect,
        }
