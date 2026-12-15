"""Antibody Binding Reference Value Object.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class AntibodyBinding:
    """Binding reference to an OEEIS empirical failure detector (Antibody)."""

    antibody_id: str
    signal1_epitope: str
    signal2_required_danger: str
    minimum_status: str = "admitted"
    description: str = ""

    def __post_init__(self) -> None:
        for name in ("antibody_id", "minimum_status"):
            value = getattr(self, name)
            if type(value) is not str or not value.strip():
                raise ValueError(f"ANTIBODY_BINDING_INVALID: {name}")
        for name in ("signal1_epitope", "signal2_required_danger"):
            if type(getattr(self, name)) is not str:
                raise ValueError(f"ANTIBODY_BINDING_INVALID: {name}")


__all__ = ["AntibodyBinding"]
