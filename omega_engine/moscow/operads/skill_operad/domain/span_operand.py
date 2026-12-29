from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field
from typing import Callable, Sequence
from .colours import ADMITTED_FINITE_COLOURS, Colour
from .errors import ArityMismatchError, DomainError, IllTypedCompositionError, InvalidColourError
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.invalid_span_error import InvalidSpanError
from .span_operands_support import _infer_colour_from_heading, partition_markdown_document


@dataclass(frozen=True)
class SpanOperand:
    """An exact, content-addressed text span acting as an operand in a coloured multicategory."""

    file_path: str
    start_line: int
    end_line: int
    byte_offset: int
    byte_length: int
    colour: str
    content_sha256: str
    raw_text: str
    role: str = "general"

    @classmethod
    def create(
        cls,
        *,
        file_path: object,
        start_line: object,
        end_line: object,
        byte_offset: object,
        byte_length: object,
        colour: object,
        content_sha256: object,
        raw_text: object,
        role: object = "general",
    ) -> Result[SpanOperand, InvalidSpanError | InvalidColourError]:
        """Validate untrusted span fields without turning programming defects into refusals."""
        if any(
            type(value) is not str for value in (file_path, colour, content_sha256, raw_text, role)
        ):
            return Err(
                InvalidSpanError("SPAN_TYPE_INVALID", "Span text fields require exact strings")
            )
        if any(
            type(value) is not int for value in (start_line, end_line, byte_offset, byte_length)
        ):
            return Err(InvalidSpanError("SPAN_TYPE_INVALID", "Span offsets require exact integers"))
        if colour not in ADMITTED_FINITE_COLOURS:
            return Err(
                InvalidColourError(f"Span colour '{colour}' not in admitted finite colours.")
            )
        if start_line < 1 or end_line < start_line or byte_offset < 0 or byte_length < 0:
            return Err(InvalidSpanError("SPAN_RANGE_INVALID", "Span ranges are invalid"))
        if re.fullmatch(r"[0-9a-f]{64}", content_sha256) is None:
            return Err(InvalidSpanError("DIGEST_MISMATCH", "Span digest must be lowercase SHA-256"))
        value = cls(
            file_path,
            start_line,
            end_line,
            byte_offset,
            byte_length,
            colour,
            content_sha256,
            raw_text,
            role,
        )
        checked = value.verify_integrity()
        return checked if checked.is_err else Ok(value)

    def __post_init__(self) -> None:
        if self.colour not in ADMITTED_FINITE_COLOURS:
            raise InvalidColourError(f"Span colour '{self.colour}' not in admitted finite colours.")
        if self.start_line < 1:
            raise ValueError(f"start_line must be >= 1, got {self.start_line}")
        if self.end_line < self.start_line:
            raise ValueError(
                f"end_line ({self.end_line}) cannot precede start_line ({self.start_line})"
            )
        if self.byte_offset < 0 or self.byte_length < 0:
            raise ValueError("byte_offset and byte_length must be non-negative.")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, SpanOperand)
        return (
            self.file_path == other.file_path
            and self.start_line == other.start_line
            and (self.end_line == other.end_line)
            and (self.byte_offset == other.byte_offset)
            and (self.byte_length == other.byte_length)
            and (self.colour == other.colour)
            and (self.content_sha256 == other.content_sha256)
            and (self.role == other.role)
            and (self.raw_text == other.raw_text)
        )

    def verify_integrity(self) -> Result[bool, InvalidSpanError]:
        """Verify that the raw_text matches byte_length, content_sha256, and contains no BOM."""
        try:
            raw_bytes = self.raw_text.encode("utf-8")
        except UnicodeError:
            return Err(
                InvalidSpanError("SPAN_ENCODING_INVALID", "Span text must encode as strict UTF-8")
            )
        if raw_bytes.startswith(b"\xef\xbb\xbf"):
            return Err(
                InvalidSpanError(
                    "UTF8_BOM_DETECTED", f"Span in {self.file_path} contains forbidden UTF-8 BOM."
                )
            )
        if len(raw_bytes) != self.byte_length:
            return Err(
                InvalidSpanError(
                    "BYTE_LENGTH_MISMATCH",
                    f"Span byte length mismatch: declared {self.byte_length}, actual {len(raw_bytes)}",
                )
            )
        computed_sha = hashlib.sha256(raw_bytes).hexdigest()
        if computed_sha != self.content_sha256:
            return Err(
                InvalidSpanError(
                    "DIGEST_MISMATCH",
                    f"Span SHA-256 mismatch: declared {self.content_sha256}, computed {computed_sha}",
                )
            )
        return Ok(True)
