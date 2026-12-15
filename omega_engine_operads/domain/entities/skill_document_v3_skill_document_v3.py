from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Tuple

from ..value_objects.content_digest import ContentDigest
from ..value_objects.identifier import DocumentId, OperationId, SkillId
from ..value_objects.operands import InstructionOperand, ResidualPackageSpan
from .composition_v3 import CompositionV3
from .document_leaf_node import DocumentLeafNode
from .document_revision_key import DocumentRevisionKey
from .operation_v3 import OperationV3


@dataclass(slots=True)
class SkillDocumentV3:
    """SkillDocumentV3 Aggregate Entity.

    Entities possess persistent identity (document_id).
    Mutable entities are explicitly unhashable (__hash__ = None) to maintain
    Python's hash-table contract. Revision equality and revision hashing are
    represented separately via DocumentRevisionKey.
    """

    document_id: DocumentId
    skill_id: SkillId
    source_relative_path: str
    raw_digest: ContentDigest
    semantic_digest: ContentDigest
    leaf_nodes: Tuple[DocumentLeafNode, ...] = ()
    operands: Tuple[InstructionOperand, ...] = ()
    operations: Tuple[OperationV3, ...] = ()
    compositions: Tuple[CompositionV3, ...] = ()
    residual_spans: Tuple[ResidualPackageSpan, ...] = ()
    proven_root_operation_id: Optional[OperationId] = None
    source_content_complete: bool = True

    # Explicitly unhashable mutable entity
    __hash__ = None  # type: ignore[assignment]

    def __post_init__(self) -> None:
        if not isinstance(self.document_id, DocumentId):
            raise TypeError(f"document_id must be DocumentId, got {type(self.document_id).__name__}")
        if not isinstance(self.skill_id, SkillId):
            raise TypeError(f"skill_id must be SkillId, got {type(self.skill_id).__name__}")
        if not isinstance(self.source_relative_path, str):
            raise TypeError(f"source_relative_path must be str, got {type(self.source_relative_path).__name__}")
        if not isinstance(self.raw_digest, ContentDigest):
            raise TypeError(f"raw_digest must be ContentDigest, got {type(self.raw_digest).__name__}")
        if not isinstance(self.semantic_digest, ContentDigest):
            raise TypeError(f"semantic_digest must be ContentDigest, got {type(self.semantic_digest).__name__}")

        # Defensively freeze collections
        leaves_tuple = tuple(self.leaf_nodes)
        for i, node in enumerate(leaves_tuple):
            if not isinstance(node, DocumentLeafNode):
                raise TypeError(f"leaf_nodes[{i}] must be DocumentLeafNode, got {type(node).__name__}")
        self.leaf_nodes = leaves_tuple

        operands_tuple = tuple(self.operands)
        for i, operand in enumerate(operands_tuple):
            if not isinstance(operand, InstructionOperand):
                raise TypeError(f"operands[{i}] must be InstructionOperand, got {type(operand).__name__}")
        self.operands = operands_tuple

        operations_tuple = tuple(self.operations)
        for i, op in enumerate(operations_tuple):
            if not isinstance(op, OperationV3):
                raise TypeError(f"operations[{i}] must be OperationV3, got {type(op).__name__}")
        self.operations = operations_tuple

        compositions_tuple = tuple(self.compositions)
        for i, comp in enumerate(compositions_tuple):
            if not isinstance(comp, CompositionV3):
                raise TypeError(f"compositions[{i}] must be CompositionV3, got {type(comp).__name__}")
        self.compositions = compositions_tuple

        residuals_tuple = tuple(self.residual_spans)
        for i, res in enumerate(residuals_tuple):
            if not isinstance(res, ResidualPackageSpan):
                raise TypeError(f"residual_spans[{i}] must be ResidualPackageSpan, got {type(res).__name__}")
        self.residual_spans = residuals_tuple

        if self.proven_root_operation_id is not None and not isinstance(self.proven_root_operation_id, OperationId):
            raise TypeError(
                f"proven_root_operation_id must be OperationId, got {type(self.proven_root_operation_id).__name__}"
            )

    def __eq__(self, other: object) -> bool:
        """Entity equality is based on persistent identity."""
        if not isinstance(other, SkillDocumentV3):
            return False
        return self.document_id == other.document_id

    @property
    def revision_key(self) -> DocumentRevisionKey:
        """Produce an immutable revision key for revision hashing and deduplication."""
        return DocumentRevisionKey(self.document_id, self.raw_digest)

    def matches_revision(self, other: SkillDocumentV3) -> bool:
        """Check exact revision equality across identity and content digests."""
        if not isinstance(other, SkillDocumentV3):
            return False
        return (
            self.document_id == other.document_id
            and self.raw_digest == other.raw_digest
            and self.semantic_digest == other.semantic_digest
        )

    def get_operation(self, op_id: OperationId) -> Optional[OperationV3]:
        for op in self.operations:
            if op.operation_id == op_id:
                return op
        return None


__all__ = [
    "DocumentLeafNode",
    "DocumentRevisionKey",
    "SkillDocumentV3",
]
