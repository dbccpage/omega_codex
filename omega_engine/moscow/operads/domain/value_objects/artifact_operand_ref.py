"""Artifact-reference value object holding schema, colour, and digest references."""

from __future__ import annotations

from dataclasses import dataclass

from .content_digest import ContentDigest
from .identifier import ColourId, SchemaRef


@dataclass(frozen=True, slots=True)
class ArtifactOperandRef:
    """Artifact-reference value object holding schema, colour, and digest references.

    Note: Holds cryptographic and domain references; admission status belongs to the surrounding verified process.
    """

    provenance_digest: ContentDigest
    colour_id: ColourId
    schema_ref: SchemaRef
    schema_digest: ContentDigest
    validator_digest: ContentDigest

    def __post_init__(self) -> None:
        if not isinstance(self.provenance_digest, ContentDigest):
            raise TypeError(
                f"provenance_digest must be ContentDigest, got {type(self.provenance_digest).__name__}"
            )
        if not isinstance(self.colour_id, ColourId):
            raise TypeError(
                f"colour_id must be ColourId, got {type(self.colour_id).__name__}"
            )
        if not isinstance(self.schema_ref, SchemaRef):
            raise TypeError(
                f"schema_ref must be SchemaRef, got {type(self.schema_ref).__name__}"
            )
        if not isinstance(self.schema_digest, ContentDigest):
            raise TypeError(
                f"schema_digest must be ContentDigest, got {type(self.schema_digest).__name__}"
            )
        if not isinstance(self.validator_digest, ContentDigest):
            raise TypeError(
                f"validator_digest must be ContentDigest, got {type(self.validator_digest).__name__}"
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.provenance_digest == other.provenance_digest
            and self.colour_id == other.colour_id
            and self.schema_ref == other.schema_ref
            and self.schema_digest == other.schema_digest
            and self.validator_digest == other.validator_digest
        )

    def __hash__(self) -> int:
        return hash((
            type(self),
            self.provenance_digest,
            self.colour_id,
            self.schema_ref,
            self.schema_digest,
            self.validator_digest,
        ))
