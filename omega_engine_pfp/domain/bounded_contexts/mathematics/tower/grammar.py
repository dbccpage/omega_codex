"""MSS-N Grammar packets; parsing and level activation run in the Rust host.

AuthorityEffect: None.

The grammar::

    packet  ::= diff | atom | app
    diff    ::= <>
    atom    ::= <word>
    app     ::= op<packet*>
    word    ::= alnum+          (Sigma36: 0-9, a-z)

`parse` and `is_active_at_level` are decided by `omega_symbol_game::mssn_tower`
(action `pfp_tower_parse`, profile `grammar`) through `PfpTowerPort`. This
module keeps the packet value types, their wire encoding and the decoding of
the native answer. A host that cannot answer raises `PfpTowerUnavailable`.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

from omega_engine_pfp.domain.ports.pfp_tower_port import PfpTowerUnavailable, get_pfp_tower_port

__all__ = [
    "Packet",
    "Diff",
    "Atom",
    "App",
    "GrammarError",
    "SIGMA_36",
    "parse",
    "serialize",
    "is_active_at_level",
]

SIGMA_36: frozenset[str] = frozenset("0123456789abcdefghijklmnopqrstuvwxyz")


@dataclass(frozen=True)
class Diff:
    """The unique empty atom `<>`."""

    def __repr__(self) -> str:  # pragma: no cover - trivial
        return "Diff()"

    def serialize(self) -> str:
        return "<>"

    def __str__(self) -> str:
        return self.serialize()


@dataclass(frozen=True)
class Atom:
    """A named atom `<word>`. `word` is a nonempty string over Sigma36."""

    word: str

    def __post_init__(self) -> None:
        if type(self.word) is not str:
            raise TypeError("Atom.word must be a string")
        if not self.word:
            raise ValueError("Atom.word must be nonempty (use Diff() for <>)")
        bad = set(self.word) - SIGMA_36
        if bad:
            raise ValueError(f"Atom.word contains glyphs outside Sigma36: {sorted(bad)!r}")

    @property
    def value(self) -> str:
        """The atom payload as used by typed packet contracts."""
        return self.word

    def serialize(self) -> str:
        return f"<{self.word}>"

    def __str__(self) -> str:
        return self.serialize()

    def is_binary(self) -> bool:
        return set(self.word) <= {"0", "1"}

    def as_binary_int(self) -> int:
        if not self.is_binary():
            raise ValueError("atom is not binary")
        return int(self.word, 2)


@dataclass(frozen=True)
class App:
    """An application `op<child1 child2 ...>`. Zero or more children."""

    children: tuple["Packet", ...]

    def __post_init__(self) -> None:
        if type(self.children) is not tuple or any(
            type(c) not in (Diff, Atom, App) for c in self.children
        ):
            raise TypeError("App.children must be a tuple of canonical packet nodes")

    @property
    def opcode(self) -> str | None:
        return self.children[0].word if self.children and type(self.children[0]) is Atom else None

    @property
    def opcode_node(self) -> "Packet":
        if not self.children:
            raise ValueError("untyped application has no opcode")
        return self.children[0]

    @property
    def arguments(self) -> tuple["Packet", ...]:
        return self.children[1:]

    def arity(self) -> int:
        return len(self.arguments)

    def serialize(self) -> str:
        return "op<" + "".join(c.serialize() for c in self.children) + ">"

    def __str__(self) -> str:
        return self.serialize()


Packet = Diff | Atom | App


class GrammarError(ValueError):
    """A Grammar syntax error, as the native parser reported it.

    `reason` is the parser's own first-point-of-failure diagnosis and
    `position` is the character index where it stopped.
    """

    def __init__(self, message: str, *, reason: str, position: int) -> None:
        super().__init__(f"{message} (at position {position}): {reason}")
        self.reason = reason
        self.position = position


def decode_packet(node: Any) -> Packet:
    """Rebuild a packet from the host's JSON form (`t`: diff, atom with `w`, app with `c`)."""
    if not isinstance(node, Mapping):
        raise PfpTowerUnavailable("malformed packet in the host answer")
    kind = node.get("t")
    if kind == "diff":
        return Diff()
    if kind == "atom":
        return Atom(node.get("w"))
    if kind == "app" and isinstance(node.get("c"), list):
        return App(tuple(decode_packet(child) for child in node["c"]))
    raise PfpTowerUnavailable("malformed packet in the host answer")


def native_parse(text: str, profile: str, level: int | None = None) -> Mapping[str, Any]:
    """The host's parse answer; `ok` false carries `error` (kind, message, reason, position)."""
    if type(text) is not str:
        raise TypeError("packet text must be a string")
    answer = get_pfp_tower_port().parse(text, profile, level)
    error = answer.get("error")
    if answer.get("ok") is False and isinstance(error, Mapping) and error.get("kind") == "depth":
        raise RecursionError(str(error.get("message")))
    return answer


def parse(text: str) -> Packet:
    """Parse a COMPLETE input as exactly one outer packet; raise GrammarError otherwise."""
    answer = native_parse(text, "grammar")
    if answer.get("ok") is True:
        return decode_packet(answer.get("packet"))
    error = answer.get("error")
    if not isinstance(error, Mapping):
        raise PfpTowerUnavailable("pfp_tower_parse answered without a packet or an error")
    raise GrammarError(str(error["message"]), reason=str(error["reason"]), position=int(error["position"]))


def serialize(packet: Packet) -> str:
    """The canonical wire text; `serialize(parse(x)) == x` for every valid `x`."""
    if type(packet) not in (Diff, Atom, App):
        raise TypeError(f"unknown packet type: {type(packet)!r}")
    return packet.serialize()


def is_active_at_level(packet: Packet, level: int) -> bool:
    """Is `packet` semantically legal at MSS level `level`? (levels 0 and 1 are declared)."""
    if type(level) is bool:
        level = int(level)
    if type(level) is not int:
        raise ValueError(f"no declared active alphabet for level {level!r}")
    answer = native_parse(serialize(packet), "grammar", level)
    if answer.get("ok") is not True:
        raise PfpTowerUnavailable("a serialized packet failed to parse natively")
    if "level_error" in answer:
        raise ValueError(str(answer["level_error"]))
    active = answer.get("active")
    if type(active) is not bool:
        raise PfpTowerUnavailable("pfp_tower_parse answered without an activation flag")
    return active
