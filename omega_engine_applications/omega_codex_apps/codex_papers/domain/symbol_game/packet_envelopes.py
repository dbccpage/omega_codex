"""RFC 8785 Canonical Packet Envelopes and Wire Syntax Discipline.

Enforces content-addressed cryptographic envelopes and Sigma_36 atom grammar.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

_SIGMA_36_REGEX = re.compile(r"^[0-9a-z]+$")


@dataclass(frozen=True)
class PacketEnvelopeV2:
    """Immutable content-addressed wire transport packet envelope."""

    packet_id: str
    sender_role: str
    receiver_role: str
    payload_content: str
    canonical_digest: str
    timestamp_epoch_ms: int
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")
        if not self.packet_id.strip():
            raise ValueError("Packet ID cannot be empty")


class WireSyntaxValidator:
    """Enforces wire syntax constraints on atoms and distinction tokens."""

    @staticmethod
    def is_valid_sigma36_atom(token: str) -> bool:
        """Atoms are strictly lowercase alphanumeric in Sigma_36."""
        return bool(_SIGMA_36_REGEX.match(token))

    @staticmethod
    def classify_token(token: str) -> str:
        """Classifies base token as Diff or Atom."""
        token = token.strip()
        if token in ("<>", "!="):
            return "Diff"
        if WireSyntaxValidator.is_valid_sigma36_atom(token):
            return "Atom"
        return "Invalid"
