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
from .declared_substitution_binding_v1 import DeclaredSubstitutionBindingV1
from .instruction_atom_binding_v1 import InstructionAtomBindingV1
from .meta_skill_binding_v1 import MetaSkillBindingV1
from .node_assignment_v1 import NodeAssignmentV1
from .skill_family_binding_v1 import SkillFamilyBindingV1
from .skill_lifecycle_binding_v1 import SkillLifecycleBindingV1


@dataclass(frozen=True)
class EstateCatalogV2:
    """Derived V2 binding over an immutable V1 catalog."""

    catalog_id: str
    base_catalog: EstateCatalogSnapshotV1
    instruction_atoms: tuple[InstructionAtomBindingV1, ...]
    lifecycles: tuple[SkillLifecycleBindingV1, ...]
    families: tuple[SkillFamilyBindingV1, ...]
    meta_skills: tuple[MetaSkillBindingV1, ...]
    node_assignments: tuple[NodeAssignmentV1, ...]
    declared_substitutions: tuple[DeclaredSubstitutionBindingV1, ...]
    anti_skills: MappingProxyType[str, CatalogAntiSkillRefV1]
    source_manifest_digest: str = ""
    schema_version: str = SCHEMA_ESTATE_CATALOG_V2
    authority_effect: str = "None"
    catalog_digest: str = ""

    def __init__(
        self,
        *,
        catalog_id: str,
        base_catalog: EstateCatalogSnapshotV1,
        instruction_atoms: Sequence[InstructionAtomBindingV1],
        lifecycles: Sequence[SkillLifecycleBindingV1],
        families: Sequence[SkillFamilyBindingV1],
        meta_skills: Sequence[MetaSkillBindingV1],
        node_assignments: Sequence[NodeAssignmentV1],
        anti_skills: Mapping[str, CatalogAntiSkillRefV1],
        declared_substitutions: Sequence[DeclaredSubstitutionBindingV1] = (),
        source_manifest_digest: str = "",
        schema_version: str = SCHEMA_ESTATE_CATALOG_V2,
        authority_effect: str = "None",
        catalog_digest: str = "",
    ) -> None:
        _text(catalog_id, "catalog_id")
        if not isinstance(base_catalog, EstateCatalogSnapshotV1):
            raise TypeError("base_catalog must be EstateCatalogSnapshotV1")
        if schema_version != SCHEMA_ESTATE_CATALOG_V2:
            raise ValueError("unsupported estate catalog schema")
        _authority_none(authority_effect)
        object.__setattr__(self, "catalog_id", catalog_id)
        object.__setattr__(self, "base_catalog", base_catalog)
        object.__setattr__(self, "instruction_atoms", tuple(instruction_atoms))
        object.__setattr__(self, "lifecycles", tuple(lifecycles))
        object.__setattr__(self, "families", tuple(families))
        object.__setattr__(self, "meta_skills", tuple(meta_skills))
        object.__setattr__(self, "node_assignments", tuple(node_assignments))
        object.__setattr__(self, "declared_substitutions", tuple(declared_substitutions))
        object.__setattr__(self, "anti_skills", MappingProxyType(dict(anti_skills)))
        if source_manifest_digest:
            _sha256(source_manifest_digest, "source_manifest_digest")
        object.__setattr__(self, "source_manifest_digest", source_manifest_digest)
        object.__setattr__(self, "schema_version", schema_version)
        object.__setattr__(self, "authority_effect", "None")
        skill_ids = set(base_catalog.skills)
        for binding in self.lifecycles:
            if binding.skill_id not in skill_ids:
                raise ValueError(f"lifecycle references unknown skill: {binding.skill_id}")
            if (
                binding.lifecycle_status == "BOUND"
                and base_catalog.skills[binding.skill_id].operation.declaration_status
                != DECLARATION_STRICT_EXPLICIT
            ):
                raise ValueError("BOUND lifecycle requires a strict explicit operation declaration")
        if len({item.skill_id for item in self.lifecycles}) != len(self.lifecycles):
            raise ValueError("duplicate lifecycle binding")
        if len({item.atom_id for item in self.instruction_atoms}) != len(self.instruction_atoms):
            raise ValueError("duplicate instruction atom id")
        if len({item.key for item in self.node_assignments}) != len(self.node_assignments):
            raise ValueError("duplicate node assignment")
        if len({item.key for item in self.declared_substitutions}) != len(
            self.declared_substitutions
        ):
            raise ValueError("duplicate declared substitution")
        bound_skill_ids = {
            item.skill_id for item in self.lifecycles if item.lifecycle_status == "BOUND"
        }
        for item in self.declared_substitutions:
            if item.outer_id not in bound_skill_ids or item.inner_id not in bound_skill_ids:
                raise ValueError("declared substitution must reference strictly BOUND operations")
        for atom in self.instruction_atoms:
            if atom.skill_id not in skill_ids:
                raise ValueError(f"atom references unknown skill: {atom.skill_id}")
        for family in self.families:
            if not set(family.skill_ids).issubset(skill_ids):
                raise ValueError(f"family {family.family_id} references unknown skill")
        for key, ref in self.anti_skills.items():
            if key != ref.anti_skill_id:
                raise ValueError("anti-skill map key must equal anti_skill_id")
        payload = self._payload()
        computed = f"sha256:{hashlib.sha256(canonical_json_bytes(payload)).hexdigest()}"
        if catalog_digest and _sha256(catalog_digest, "catalog_digest") != computed:
            raise ValueError("catalog_digest does not match canonical catalog content")
        object.__setattr__(self, "catalog_digest", computed)

    def _payload(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "catalog_id": self.catalog_id,
            "base_catalog": self.base_catalog.to_dict(),
            "instruction_atoms": [item.to_dict() for item in self.instruction_atoms],
            "lifecycles": [item.to_dict() for item in self.lifecycles],
            "families": [item.to_dict() for item in self.families],
            "meta_skills": [item.to_dict() for item in self.meta_skills],
            "node_assignments": [item.to_dict() for item in self.node_assignments],
            "declared_substitutions": [item.to_dict() for item in self.declared_substitutions],
            "anti_skills": {
                key: value.to_dict() for key, value in sorted(self.anti_skills.items())
            },
            "source_manifest_digest": self.source_manifest_digest,
            "authority_effect": self.authority_effect,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "catalog_digest": self.catalog_digest}

    def canonical_bytes(self) -> bytes:
        return canonical_json_bytes(self.to_dict())

    def bound_operations(self) -> MappingProxyType[str, SkillOperationV1]:
        """Operations of BOUND lifecycles, keyed by skill id. Not a digest-bearing field."""
        bound: dict[str, SkillOperationV1] = {}
        for item in self.lifecycles:
            if item.lifecycle_status != "BOUND":
                continue
            bound[item.skill_id] = self.base_catalog.skills[item.skill_id].operation
        return MappingProxyType(bound)
