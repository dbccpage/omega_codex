"""Typed operadic operation representation.

AuthorityEffect: None
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class TypedOp:
    """A colour-typed operadic operation with token cost and idempotency flag."""

    op_id: str
    input_colour: str
    output_colour: str
    kind: str = "context"
    prompt_digest: str = ""
    normalizer_id: str = ""
    checker_id: str = ""
    cost_tokens: int = 0
    idempotent_key: str = ""
    is_idempotent: bool = False

    @property
    def id(self) -> str:
        return self.op_id

    @property
    def in_colour(self) -> str:
        return self.input_colour

    @property
    def out_colour(self) -> str:
        return self.output_colour

    @property
    def trace_atom(self) -> tuple[str, str, str, str]:
        return (self.op_id, self.kind, self.input_colour, self.output_colour)
