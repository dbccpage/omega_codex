"""Immune Fence Binding Value Object.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class ImmuneFenceBinding:
    """Opt-in retrieval scope and renderer limits for a prompt template."""

    template_id: str
    template_version: str
    domain: str
    tags: tuple[str, ...]
    stage: str
    prompt_field: str
    required_antibody_ids: tuple[str, ...] = ()
    max_antibodies: int = 3
    max_bytes: int = 2048

    def __post_init__(self) -> None:
        for name in ("template_id", "template_version", "domain", "stage", "prompt_field"):
            value = getattr(self, name)
            if type(value) is not str or not value.strip():
                raise ValueError(f"IMMUNE_BINDING_INVALID: {name}")
        for name in ("tags", "required_antibody_ids"):
            values = getattr(self, name)
            if not isinstance(values, (tuple, list)) or any(type(v) is not str or not v.strip() for v in values):
                raise ValueError(f"IMMUNE_BINDING_INVALID: {name}")
            if len(set(values)) != len(values):
                raise ValueError(f"IMMUNE_BINDING_DUPLICATE: {name}")
            object.__setattr__(self, name, tuple(values))
        if type(self.max_antibodies) is not int or not 1 <= self.max_antibodies <= 3:
            raise ValueError("IMMUNE_FENCE_LIMIT_INVALID")
        if type(self.max_bytes) is not int or not 33 <= self.max_bytes <= 2048:
            raise ValueError("IMMUNE_FENCE_LIMIT_INVALID")


__all__ = ["ImmuneFenceBinding"]
