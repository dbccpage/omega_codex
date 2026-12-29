from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field
from typing import Callable, Sequence
from .colours import ADMITTED_FINITE_COLOURS, Colour
from .errors import ArityMismatchError, DomainError, IllTypedCompositionError, InvalidColourError
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .span_operands_support import _infer_colour_from_heading, partition_markdown_document
from .span_operand import SpanOperand


@dataclass(frozen=True)
class DocumentSpanPartition:
    """The exhaustive partition of a skill or rule document into typed span operands."""

    file_path: str
    total_lines: int
    total_bytes: int
    spans: tuple[SpanOperand, ...]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, DocumentSpanPartition)
        return (
            self.file_path == other.file_path
            and self.total_lines == other.total_lines
            and (self.total_bytes == other.total_bytes)
            and (self.spans == other.spans)
        )

    def get_spans_by_colour(self, colour: str) -> list[SpanOperand]:
        return [s for s in self.spans if s.colour == colour]

    def get_spans_by_role(self, role: str) -> list[SpanOperand]:
        return [s for s in self.spans if s.role == role]
