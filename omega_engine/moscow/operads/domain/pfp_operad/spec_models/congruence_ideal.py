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
class CongruenceIdeal(SpecificationMetadata):
    ideal_id: Identifier
    relation_artifact_id: Identifier
    substitution_closure: BoundObligation
    action: Literal["quotient_declaration", "typed_null_tree"]
    enforcement_status: Literal["not_executed"] = "not_executed"

    @model_validator(mode="after")
    def relation_binding(self) -> Self:
        if self.relation_artifact_id not in self.substitution_closure.subject_artifact_ids:
            raise ValueError("ideal obligation must bind the declared relation")
        return self

