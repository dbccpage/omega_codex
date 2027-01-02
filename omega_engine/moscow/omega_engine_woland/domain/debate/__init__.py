"""Woland Retinue Debate Domain.

Defines the roles, gates, and prosecution mechanisms for characters
in Woland's adversarial retinue debate.

AuthorityEffect: None.
"""

from __future__ import annotations

from .hella import (
    AdmittedSpecRecordV1,
    HellaDebateRole,
    HellaObjectionV1,
)
from .koroviev import (
    KorovievDebateRole,
    KorovievProsecutionV1,
)

__all__ = [
    "AdmittedSpecRecordV1",
    "HellaDebateRole",
    "HellaObjectionV1",
    "KorovievDebateRole",
    "KorovievProsecutionV1",
]
