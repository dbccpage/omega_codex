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
class SourceDocument(SpecificationMetadata):
    source_id: Identifier
    artifact_id: Identifier
    content_utf8: Annotated[StrictStr, Field(max_length=65_536)]
    coordinate_profile: Literal["utf8-bytes-half-open-v1"] = "utf8-bytes-half-open-v1"

