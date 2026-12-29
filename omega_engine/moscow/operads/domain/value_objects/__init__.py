"""Value objects for OEWAS V3 domain."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .artifact_operand_ref import ArtifactOperandRef
    from .authority import AUTHORITY_RANK, AuthorityEffect, authority_rank, compare_authority
    from .byte_span import SourceByteSpan
    from .content_digest import ContentDigest
    from .identifier import (
        CausationId,
        ColourId,
        CorrelationId,
        DocumentId,
        EstateRef,
        IdempotencyKey,
        OperandId,
        OperationId,
        SchemaRef,
        SkillId,
        WorkflowId,
    )
    from .instruction_operand import InstructionOperand
    from .lifecycle_facets import (
        AdmissionFacet,
        DeclarationFacet,
        ExecutorBindingFacet,
        SchemaBindingFacet,
        SkillLifecycleState,
        SkillLifecycleV3,
        TermsFacet,
        ValidationFacet,
    )
    from .planning import PlanSearchRequestV1
    from .port_spec import PortSpecV3
    from .residual_package_span import ResidualPackageSpan
    from .skill_budget_policy import (
        CANONICAL_SKILL_BUDGET_POLICY,
        SkillBudgetPolicy,
    )

__all__ = [
    'AUTHORITY_RANK',
    'AdmissionFacet',
    'ArtifactOperandRef',
    'AuthorityEffect',
    'CANONICAL_SKILL_BUDGET_POLICY',
    'CausationId',
    'ColourId',
    'ContentDigest',
    'CorrelationId',
    'DeclarationFacet',
    'DocumentId',
    'EstateRef',
    'ExecutorBindingFacet',
    'IdempotencyKey',
    'InstructionOperand',
    'OperandId',
    'OperationId',
    'PlanSearchRequestV1',
    'PortSpecV3',
    'ResidualPackageSpan',
    'SchemaBindingFacet',
    'SchemaRef',
    'SkillBudgetPolicy',
    'SkillId',
    'SkillLifecycleState',
    'SkillLifecycleV3',
    'SourceByteSpan',
    'TermsFacet',
    'ValidationFacet',
    'WorkflowId',
    'authority_rank',
    'compare_authority',
]

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'AUTHORITY_RANK': ('.authority', 'AUTHORITY_RANK'),
    'AuthorityEffect': ('.authority', 'AuthorityEffect'),
    'authority_rank': ('.authority', 'authority_rank'),
    'compare_authority': ('.authority', 'compare_authority'),
    'SourceByteSpan': ('.byte_span', 'SourceByteSpan'),
    'ContentDigest': ('.content_digest', 'ContentDigest'),
    'CausationId': ('.identifier', 'CausationId'),
    'ColourId': ('.identifier', 'ColourId'),
    'CorrelationId': ('.identifier', 'CorrelationId'),
    'DocumentId': ('.identifier', 'DocumentId'),
    'EstateRef': ('.identifier', 'EstateRef'),
    'IdempotencyKey': ('.identifier', 'IdempotencyKey'),
    'OperandId': ('.identifier', 'OperandId'),
    'OperationId': ('.identifier', 'OperationId'),
    'SchemaRef': ('.identifier', 'SchemaRef'),
    'SkillId': ('.identifier', 'SkillId'),
    'WorkflowId': ('.identifier', 'WorkflowId'),
    'AdmissionFacet': ('.lifecycle_facets', 'AdmissionFacet'),
    'DeclarationFacet': ('.lifecycle_facets', 'DeclarationFacet'),
    'ExecutorBindingFacet': ('.lifecycle_facets', 'ExecutorBindingFacet'),
    'SchemaBindingFacet': ('.lifecycle_facets', 'SchemaBindingFacet'),
    'SkillLifecycleV3': ('.lifecycle_facets', 'SkillLifecycleV3'),
    'SkillLifecycleState': ('.lifecycle_facets', 'SkillLifecycleState'),
    'TermsFacet': ('.lifecycle_facets', 'TermsFacet'),
    'ValidationFacet': ('.lifecycle_facets', 'ValidationFacet'),
    'ArtifactOperandRef': ('.artifact_operand_ref', 'ArtifactOperandRef'),
    'InstructionOperand': ('.instruction_operand', 'InstructionOperand'),
    'ResidualPackageSpan': ('.residual_package_span', 'ResidualPackageSpan'),
    'PlanSearchRequestV1': ('.planning', 'PlanSearchRequestV1'),
    'PortSpecV3': ('.port_spec', 'PortSpecV3'),
    'SkillBudgetPolicy': ('.skill_budget_policy', 'SkillBudgetPolicy'),
    'CANONICAL_SKILL_BUDGET_POLICY': ('.skill_budget_policy', 'CANONICAL_SKILL_BUDGET_POLICY'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
