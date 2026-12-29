"""Imported legacy skill value object.

AuthorityEffect: None
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .typed_op import TypedOp


@dataclass(frozen=True, slots=True)
class ImportedSkill:
    """An imported legacy skill definition with token cost and context metadata."""

    name: str
    description: str = ""
    body: str = ""
    path: str = ""
    token_cost: int = 0
    prompt_digest: str = ""
    in_colour: str = "Contract"
    out_colour: str = "Contract"
    deny_patterns: tuple[str, ...] = ()
    is_idempotent: bool = False

    @property
    def text(self) -> str:
        return f"## Skill: {self.name}\n{self.description}\n\n{self.body.strip()}\n"

    def as_op(self, in_colour: str = "Contract", out_colour: str = "Contract") -> TypedOp:
        from .typed_op import TypedOp

        return TypedOp(
            op_id=f"skill:{self.name}",
            input_colour=in_colour or self.in_colour,
            output_colour=out_colour or self.out_colour,
            kind="context",
            prompt_digest=self.prompt_digest,
            cost_tokens=self.token_cost,
            idempotent_key=self.prompt_digest,
            is_idempotent=self.is_idempotent,
        )
