from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from types import MappingProxyType
from typing import Mapping

from ..errors import DomainInvariantError
from ..value_objects.content_digest import ContentDigest
from ..value_objects.identifier import EstateRef, OperationId, SkillId
from .capability_slice_v3 import CapabilitySliceV3
from .operation_v3 import OperationV3
from .skill_document_v3 import SkillDocumentV3


@dataclass(frozen=True, slots=True)
class EstateCatalogV3:
    catalog_id: str
    estate_ref: EstateRef
    epoch: int
    compiled_at: datetime
    skills: Mapping[SkillId, SkillDocumentV3]
    operations: Mapping[OperationId, OperationV3]
    capability_slices: Mapping[str, CapabilitySliceV3]
    aliases: Mapping[str, OperationId]
    catalog_digest: ContentDigest
    storage_digest: ContentDigest | None = None
    storage_integrity_valid: bool = True

    def __post_init__(self) -> None:
        if not isinstance(self.catalog_id, str):
            raise TypeError(f"catalog_id must be str, got {type(self.catalog_id).__name__}")
        stripped_catalog_id = self.catalog_id.strip()
        if not stripped_catalog_id:
            raise DomainInvariantError(
                code="INVALID_CATALOG_ID",
                message="catalog_id must be a non-empty string",
                locus="EstateCatalogV3.__post_init__",
            )
        object.__setattr__(self, "catalog_id", stripped_catalog_id)

        if not isinstance(self.estate_ref, EstateRef):
            raise TypeError(f"estate_ref must be EstateRef, got {type(self.estate_ref).__name__}")

        if isinstance(self.epoch, bool) or not isinstance(self.epoch, int) or self.epoch < 1:
            raise DomainInvariantError(
                code="INVALID_CATALOG_EPOCH",
                message=f"epoch must be a positive integer, got {self.epoch!r}",
                locus="EstateCatalogV3.__post_init__",
            )

        if not isinstance(self.compiled_at, datetime):
            raise TypeError(f"compiled_at must be datetime, got {type(self.compiled_at).__name__}")

        if not isinstance(self.catalog_digest, ContentDigest):
            raise TypeError(f"catalog_digest must be ContentDigest, got {type(self.catalog_digest).__name__}")

        # Defensively copy and validate caller-owned skills dictionary
        copied_skills: dict[SkillId, SkillDocumentV3] = dict(self.skills)
        for k, v in copied_skills.items():
            if not isinstance(k, SkillId):
                raise TypeError(f"skills key must be SkillId, got {type(k).__name__}")
            if not isinstance(v, SkillDocumentV3):
                raise TypeError(f"skills[{k}] must be SkillDocumentV3, got {type(v).__name__}")
            if k != v.skill_id:
                raise DomainInvariantError(
                    code="MISMATCHED_SKILL_KEY",
                    message=f"Skill key '{k.value}' does not match contained skill_id '{v.skill_id.value}'",
                    locus="EstateCatalogV3.__post_init__",
                )
        object.__setattr__(self, "skills", MappingProxyType(copied_skills))

        # Defensively copy and validate caller-owned operations dictionary
        copied_operations: dict[OperationId, OperationV3] = dict(self.operations)
        for k, v in copied_operations.items():
            if not isinstance(k, OperationId):
                raise TypeError(f"operations key must be OperationId, got {type(k).__name__}")
            if not isinstance(v, OperationV3):
                raise TypeError(f"operations[{k}] must be OperationV3, got {type(v).__name__}")
            if k != v.operation_id:
                raise DomainInvariantError(
                    code="MISMATCHED_OPERATION_KEY",
                    message=f"Operation key '{k.value}' does not match contained operation_id '{v.operation_id.value}'",
                    locus="EstateCatalogV3.__post_init__",
                )
        object.__setattr__(self, "operations", MappingProxyType(copied_operations))

        # Defensively copy and validate caller-owned capability slices dictionary
        copied_slices: dict[str, CapabilitySliceV3] = dict(self.capability_slices)
        for k, v in copied_slices.items():
            if not isinstance(k, str) or isinstance(k, bool):
                raise TypeError(f"capability_slices key must be str, got {type(k).__name__}")
            if not isinstance(v, CapabilitySliceV3):
                raise TypeError(f"capability_slices[{k}] must be CapabilitySliceV3, got {type(v).__name__}")
            if k != v.slice_id:
                raise DomainInvariantError(
                    code="MISMATCHED_SLICE_KEY",
                    message=f"Capability slice key '{k}' does not match contained slice_id '{v.slice_id}'",
                    locus="EstateCatalogV3.__post_init__",
                )
        object.__setattr__(self, "capability_slices", MappingProxyType(copied_slices))

        # Defensively copy and validate caller-owned aliases dictionary
        copied_aliases: dict[str, OperationId] = dict(self.aliases)
        for k, v in copied_aliases.items():
            if not isinstance(k, str) or isinstance(k, bool):
                raise TypeError(f"aliases key must be str, got {type(k).__name__}")
            if not isinstance(v, OperationId):
                raise TypeError(f"aliases[{k}] must be OperationId, got {type(v).__name__}")
        object.__setattr__(self, "aliases", MappingProxyType(copied_aliases))

        # Validate consistency between document operations and catalog operations
        for skill in copied_skills.values():
            for doc_op in skill.operations:
                if doc_op.operation_id not in copied_operations:
                    raise DomainInvariantError(
                        code="MISSING_DOCUMENT_OPERATION",
                        message=(
                            f"Skill '{skill.skill_id.value}' defines operation '{doc_op.operation_id.value}' "
                            "missing from catalog operations"
                        ),
                        locus="EstateCatalogV3.__post_init__",
                    )
                catalog_op = copied_operations[doc_op.operation_id]
                if catalog_op != doc_op:
                    raise DomainInvariantError(
                        code="INCONSISTENT_DOCUMENT_OPERATION",
                        message=(
                            f"Skill '{skill.skill_id.value}' operation '{doc_op.operation_id.value}' "
                            "disagrees with catalog operation definition"
                        ),
                        locus="EstateCatalogV3.__post_init__",
                    )

        self.validate_invariants()

    def validate_invariants(self) -> None:
        """Validate consistency invariants across aggregate boundaries."""
        for alias, op_id in self.aliases.items():
            if op_id not in self.operations:
                raise DomainInvariantError(
                    code="UNKNOWN_OPERATION_ALIAS",
                    message=f"Catalog alias '{alias}' references unknown operation '{op_id.value}'",
                    locus="EstateCatalogV3.validate_invariants",
                )
        for slice_id, cap_slice in self.capability_slices.items():
            for op_id in cap_slice.operation_ids:
                if op_id not in self.operations:
                    raise DomainInvariantError(
                        code="UNKNOWN_SLICE_OPERATION",
                        message=f"Capability slice '{slice_id}' references unknown operation '{op_id.value}'",
                        locus="EstateCatalogV3.validate_invariants",
                    )

    def get_skill(self, skill_id: SkillId) -> SkillDocumentV3 | None:
        return self.skills.get(skill_id)

    def get_operation(self, op_id: OperationId) -> OperationV3 | None:
        return self.operations.get(op_id)

    def resolve_operation_id(self, alias_or_id: str | OperationId) -> OperationId | None:
        if isinstance(alias_or_id, OperationId):
            return alias_or_id if alias_or_id in self.operations else None
        if alias_or_id in self.aliases:
            return self.aliases[alias_or_id]
        direct = OperationId(alias_or_id)
        return direct if direct in self.operations else None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.catalog_id == other.catalog_id and self.catalog_digest == other.catalog_digest

    def __hash__(self) -> int:
        return hash((type(self), self.catalog_id, self.catalog_digest))

    @property
    def total_skills(self) -> int:
        return len(self.skills)

    @property
    def total_operations(self) -> int:
        return len(self.operations)


# Semantic alias: CompiledCatalogSnapshot clarifies the immutable snapshot nature
CompiledCatalogSnapshot = EstateCatalogV3

__all__ = [
    "CapabilitySliceV3",
    "CompiledCatalogSnapshot",
    "EstateCatalogV3",
]
