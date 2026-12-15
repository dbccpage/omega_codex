from __future__ import annotations
from typing import Annotated, Literal, Self
from ._types import (
    DENSITY_OWNER,
    DPO_OBLIGATIONS,
    DPO_OWNER,
    BaseModel,
    ConfigDict,
    Digest,
    Field,
    Identifier,
    Natural,
    Positive,
    RationalToken,
    StrictInt,
    StrictStr,
    _artifact_references,
    _canonical_rational,
    _require_owner_source,
    _unique,
    _unique_json_object,
    hashlib,
    model_validator,
)
from .specification_metadata import SpecificationMetadata
from .artifact_ref import ArtifactRef
from .source_document import SourceDocument
from .source_byte_span import SourceByteSpan
from .nominal_colour import NominalColour
from .bound_obligation import BoundObligation
from .congruence_ideal import CongruenceIdeal
from .operator_signature import OperatorSignature
from .leaf_node import LeafNode
from .graft_node import GraftNode
from .null_tree_node import NullTreeNode
from .graft_tree import GraftTree, TreeNode
from .dpo_declaration import DPODeclaration
from .tensor_factor import TensorFactor
from .finite_fiber import FiniteFiber
class EpistemicBundleDeclaration(SpecificationMetadata):
    """Finite vector-bundle/sheaf metadata; no gluing or cocycle solver runs."""

    bundle_id: Identifier
    base_artifact_id: Identifier
    cover_artifact_id: Identifier
    transition_artifact_id: Identifier
    sheaf_artifact_id: Identifier
    fiber_ids: Annotated[tuple[Identifier, ...], Field(min_length=1, max_length=64)]
    rank: Positive
    cocycle_obligations: Annotated[tuple[BoundObligation, ...], Field(min_length=3, max_length=32)]
    verification_status: Literal["declared_unverified_no_bundle_sheaf_or_gluing_theorem"] = (
        "declared_unverified_no_bundle_sheaf_or_gluing_theorem"
    )

    @model_validator(mode="after")
    def declared_cocycle_duties(self) -> Self:
        if len(set(self.fiber_ids)) != len(self.fiber_ids):
            raise ValueError("bundle fiber identities must be unique")
        _unique(self.cocycle_obligations, "obligation_id")
        kinds = [obligation.kind for obligation in self.cocycle_obligations]
        if len(kinds) != len(set(kinds)) or not {"identity", "inverse", "triple_overlap"} <= set(
            kinds
        ):
            raise ValueError("bundle needs distinct identity, inverse and triple-overlap duties")
        required = {
            self.base_artifact_id,
            self.cover_artifact_id,
            self.transition_artifact_id,
            self.sheaf_artifact_id,
        }
        if any(
            not required <= set(obligation.subject_artifact_ids)
            for obligation in self.cocycle_obligations
        ):
            raise ValueError(
                "cocycle obligations must bind base, cover, transition and sheaf artifacts"
            )
        return self

