"""Authority effect levels and immutable ranking for OEWAS V3 operations and terms."""

from __future__ import annotations

from enum import Enum
from types import MappingProxyType


class AuthorityEffect(str, Enum):
    NONE = "None"
    EVIDENCE_ONLY = "EvidenceOnly"
    FACT_ONLY = "FactOnly"
    STATE_TRANSITION = "StateTransition"


_AUTHORITY_RANK_MAP: dict[AuthorityEffect, int] = {
    AuthorityEffect.NONE: 0,
    AuthorityEffect.EVIDENCE_ONLY: 1,
    AuthorityEffect.FACT_ONLY: 2,
    AuthorityEffect.STATE_TRANSITION: 3,
}

# Immutable read-only mapping: protects ordinary policy use against in-place mutation
AUTHORITY_RANK: MappingProxyType[AuthorityEffect, int] = MappingProxyType(_AUTHORITY_RANK_MAP)


def authority_rank(effect: AuthorityEffect) -> int:
    """Return the integer rank for an authority effect."""
    return _AUTHORITY_RANK_MAP[effect]


def compare_authority(a: AuthorityEffect, b: AuthorityEffect) -> int:
    """Compare two authority effects. Returns <0 if a < b, 0 if a == b, >0 if a > b."""
    ra = _AUTHORITY_RANK_MAP[a]
    rb = _AUTHORITY_RANK_MAP[b]
    return (ra > rb) - (ra < rb)
