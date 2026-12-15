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
from .source_span_v1 import SourceSpanV1


@dataclass(frozen=True)
class InstructionAtomBindingV1:
    atom_id: str
    skill_id: str
    section: str
    ordinal: int
    span: SourceSpanV1
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        from .source_span_v1 import SourceSpanV1

        _text(self.atom_id, "atom_id")
        _text(self.skill_id, "skill_id")
        _text(self.section, "section")
        _integer(self.ordinal, "ordinal")
        if not isinstance(self.span, SourceSpanV1):
            raise TypeError("span must be SourceSpanV1")
        _authority_none(self.authority_effect)

    def to_dict(self) -> dict[str, Any]:
        return {
            "atom_id": self.atom_id,
            "skill_id": self.skill_id,
            "section": self.section,
            "ordinal": self.ordinal,
            "span": self.span.to_dict(),
            "authority_effect": self.authority_effect,
        }
