"""MSS-N wire packet parser (Gamma38 profile); the parse runs in the Rust host.

AuthorityEffect: None.

`parse_packet` is decided by `omega_symbol_game::mssn_tower` (action
`pfp_tower_parse`, profile `wire`): empty input and any character outside
Gamma38 are refused before the structural parse. The packet types are the
ones in `grammar`.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Union

from omega_engine_pfp.domain.ports.pfp_tower_port import PfpTowerUnavailable

from .grammar import SIGMA_36, App, Atom, Diff, decode_packet, native_parse

__all__ = [
    "SIGMA_36",
    "GAMMA_38",
    "Packet",
    "Diff",
    "Atom",
    "App",
    "GrammarError",
    "LexicalError",
    "SyntaxError",
    "parse_packet",
]

GAMMA_38: frozenset[str] = SIGMA_36 | frozenset({"<", ">"})

Packet = Union[Diff, Atom, App]


class GrammarError(ValueError):
    """Base class for MSS-N wire parsing errors."""

    def __init__(self, message: str, *, position: int, reason: str) -> None:
        super().__init__(f"{message} (at position {position}): {reason}")
        self.message = message
        self.position = position
        self.reason = reason


class LexicalError(GrammarError):
    """A character outside the Gamma38 wire alphabet."""


class SyntaxError(GrammarError):
    """Delimiter balancing, packet boundary or structural failure."""


def parse_packet(text: str) -> Packet:
    """Parse a complete input string as exactly one outer MSS packet."""
    answer = native_parse(text, "wire")
    if answer.get("ok") is True:
        return decode_packet(answer.get("packet"))
    error = answer.get("error")
    if not isinstance(error, Mapping):
        raise PfpTowerUnavailable("pfp_tower_parse answered without a packet or an error")
    kind = LexicalError if error.get("kind") == "lexical" else SyntaxError
    raise kind(str(error["message"]), position=int(error["position"]), reason=str(error["reason"]))
