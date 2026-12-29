"""Anti-Op Binding Reference Value Object.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class AntiOpBinding:
    """Binding reference to an OEWAS procedural Anti-Op / Anti-Skill."""

    op_id: str
    inspects_slot: str
    refusal_code: str
    description: str = ""

    def __post_init__(self) -> None:
        for name in ("op_id", "inspects_slot", "refusal_code"):
            value = getattr(self, name)
            if type(value) is not str or not value.strip():
                raise ValueError(f"ANTI_OP_BINDING_INVALID: {name}")


__all__ = ["AntiOpBinding"]
