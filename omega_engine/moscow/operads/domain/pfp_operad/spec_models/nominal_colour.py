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
class NominalColour(SpecificationMetadata):
    colour_id: Identifier
    payload_schema_artifact_id: Identifier
    interpretation_artifact_id: Identifier

