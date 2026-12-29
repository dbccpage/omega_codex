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
from .instruction_atom_v1 import InstructionAtomV1
from .skill_operation_v1 import SkillOperationV1


@dataclass(frozen=True)
class SkillSpecV1:
    """Full typed specification of a 1-morphism skill."""

    skill_id: str
    name: str
    description: str
    invocation: str
    operation: SkillOperationV1
    family: str
    atoms: tuple[InstructionAtomV1, ...] = ()
    file_path: str = ""
    source_digest: str = ""
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        from .skill_operation_v1 import SkillOperationV1

        _validate_name(self.skill_id, "SkillSpecV1.skill_id")
        if type(self.name) is not str:
            raise TypeError("name must be a str")
        if type(self.description) is not str:
            raise TypeError("description must be a str")
        if not isinstance(self.operation, SkillOperationV1):
            raise TypeError("operation must be a SkillOperationV1")
        if not isinstance(self.atoms, tuple):
            object.__setattr__(self, "atoms", tuple(self.atoms))
        if self.source_digest:
            _validate_digest(self.source_digest, "SkillSpecV1.source_digest")
        _validate_authority_none(self.authority_effect, "SkillSpecV1")

    def to_dict(self) -> dict[str, Any]:
        return {
            "skill_id": self.skill_id,
            "name": self.name,
            "description": self.description,
            "invocation": self.invocation,
            "operation": {
                "operation_id": self.operation.operation_id,
                "source_colours": list(self.operation.source_colours),
                "target_colour": self.operation.target_colour,
                "arity": self.operation.arity,
                "residual_effect": self.operation.residual_effect,
                "declaration_status": self.operation.declaration_status,
                "authority_effect": self.operation.authority_effect,
            },
            "family": self.family,
            "atoms": [atom.to_dict() for atom in self.atoms],
            "file_path": self.file_path,
            "source_digest": self.source_digest,
            "authority_effect": self.authority_effect,
        }
