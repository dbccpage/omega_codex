"""Evidence record and value object for residual package spans."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from ..errors import DomainInvariantError
from .byte_span import SourceByteSpan
from .content_digest import ContentDigest


@dataclass(frozen=True, slots=True)
class ResidualPackageSpan:
    """Evidence record and value object for residual package spans."""

    input_residual: str
    evidence_span: SourceByteSpan
    output_residual: str
    evidence_digest: Optional[ContentDigest] = None

    def __post_init__(self) -> None:
        if not isinstance(self.input_residual, str) or isinstance(self.input_residual, bool):
            raise TypeError(
                f"input_residual must be a string, got {type(self.input_residual).__name__}"
            )
        stripped_in = self.input_residual.strip()
        if not stripped_in:
            raise DomainInvariantError(
                code="EMPTY_INPUT_RESIDUAL",
                message="input_residual must be a non-empty string",
                locus="ResidualPackageSpan.__post_init__",
            )
        if len(stripped_in) > 512:
            raise DomainInvariantError(
                code="INPUT_RESIDUAL_TOO_LONG",
                message="input_residual exceeds maximum length of 512 characters",
                locus="ResidualPackageSpan.__post_init__",
            )
        object.__setattr__(self, "input_residual", stripped_in)

        if not isinstance(self.evidence_span, SourceByteSpan):
            raise TypeError(
                f"evidence_span must be SourceByteSpan, got {type(self.evidence_span).__name__}"
            )

        if not isinstance(self.output_residual, str) or isinstance(self.output_residual, bool):
            raise TypeError(
                f"output_residual must be a string, got {type(self.output_residual).__name__}"
            )
        stripped_out = self.output_residual.strip()
        if not stripped_out:
            raise DomainInvariantError(
                code="EMPTY_OUTPUT_RESIDUAL",
                message="output_residual must be a non-empty string",
                locus="ResidualPackageSpan.__post_init__",
            )
        if len(stripped_out) > 512:
            raise DomainInvariantError(
                code="OUTPUT_RESIDUAL_TOO_LONG",
                message="output_residual exceeds maximum length of 512 characters",
                locus="ResidualPackageSpan.__post_init__",
            )
        object.__setattr__(self, "output_residual", stripped_out)

        if self.evidence_digest is not None and not isinstance(self.evidence_digest, ContentDigest):
            raise TypeError(
                f"evidence_digest must be ContentDigest or None, got {type(self.evidence_digest).__name__}"
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.input_residual == other.input_residual
            and self.evidence_span == other.evidence_span
            and self.output_residual == other.output_residual
            and self.evidence_digest == other.evidence_digest
        )

    def __hash__(self) -> int:
        return hash((
            type(self),
            self.input_residual,
            self.evidence_span,
            self.output_residual,
            self.evidence_digest,
        ))
