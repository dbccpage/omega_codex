"""Bounded DPO rewriting of one fixed attributed directed-graph schema.

Explicit injective matches and identity-key monic interface inclusions only.
There is no match search, arbitrary schema interpreter or semantic judge.
AuthorityEffect: None.

Graph checks, digests and the rewrite step run in the native host action
`finite_dpo_evaluate` (`omega_solvers::cert_normal_forms::finite_dpo`).
`Part` and `Link` still check their own identifiers and attributes when they
are built, so a bad element is refused where it is written. A value of the
wrong Python type is sent as `null`, which the host refuses with the code the
retired Python checks used, at the same point in the same order.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Any

from ..exact.native import NativeRefusal, invoke

ACTION = "finite_dpo_evaluate"
MAX_PARTS = 128
MAX_LINKS = 256
MAX_ATTRS = 32
MAX_ATTRIBUTE_BYTES = 65536
MAX_FUEL = 1024
_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9.-]{0,95}\Z")


class RewriteRefusal(ValueError):
    """Typed, non-mutating refusal of a finite rewrite."""

    def __init__(self, code: str) -> None:
        self.code = code
        super().__init__(code)


def _call(payload: dict[str, Any]) -> Any:
    try:
        return invoke(ACTION, payload)
    except NativeRefusal as refusal:
        raise RewriteRefusal(refusal.code) from refusal


def _identifier(value: str) -> None:
    if type(value) is not str or _IDENTIFIER.fullmatch(value) is None:
        raise RewriteRefusal("INVALID_IDENTIFIER")


def _attributes(value: tuple[tuple[str, str], ...]) -> tuple[tuple[str, str], ...]:
    if type(value) is not tuple or len(value) > MAX_ATTRS:
        raise RewriteRefusal("ATTRIBUTE_BOUND")
    keys: set[str] = set()
    byte_count = 0
    for item in value:
        if type(item) is not tuple or len(item) != 2:
            raise RewriteRefusal("ATTRIBUTE_TYPE")
        key, text = item
        _identifier(key)
        if type(text) is not str or key in keys:
            raise RewriteRefusal("ATTRIBUTE_TYPE_OR_DUPLICATE")
        try:
            byte_count += len(key.encode("utf-8")) + len(text.encode("utf-8"))
        except UnicodeEncodeError as exc:
            raise RewriteRefusal("ATTRIBUTE_UTF8") from exc
        keys.add(key)
    if byte_count > MAX_ATTRIBUTE_BYTES:
        raise RewriteRefusal("ATTRIBUTE_BYTE_BOUND")
    return tuple(sorted(value))


@dataclass(frozen=True)
class Part:
    id: str
    kind: str
    attrs: tuple[tuple[str, str], ...] = ()

    def __post_init__(self) -> None:
        _identifier(self.id)
        _identifier(self.kind)
        object.__setattr__(self, "attrs", _attributes(self.attrs))


@dataclass(frozen=True)
class Link:
    id: str
    kind: str
    source: str
    target: str
    attrs: tuple[tuple[str, str], ...] = ()

    def __post_init__(self) -> None:
        for value in (self.id, self.kind, self.source, self.target):
            _identifier(value)
        object.__setattr__(self, "attrs", _attributes(self.attrs))


def _part_wire(part: object) -> dict[str, Any] | None:
    if type(part) is not Part:
        return None
    return {"id": part.id, "kind": part.kind, "attrs": [list(a) for a in part.attrs]}


def _link_wire(link: object) -> dict[str, Any] | None:
    if type(link) is not Link:
        return None
    return {
        "id": link.id,
        "kind": link.kind,
        "source": link.source,
        "target": link.target,
        "attrs": [list(a) for a in link.attrs],
    }


def _part(wire: dict[str, Any]) -> Part:
    return Part(wire["id"], wire["kind"], tuple((k, v) for k, v in wire["attrs"]))


def _link(wire: dict[str, Any]) -> Link:
    attrs = tuple((k, v) for k, v in wire["attrs"])
    return Link(wire["id"], wire["kind"], wire["source"], wire["target"], attrs)


@dataclass(frozen=True)
class FiniteACSet:
    """A checked graph. Its digest is kept as a plain attribute, not a field,
    so equality, hashing and `asdict` see only parts and links."""

    parts: tuple[Part, ...] = ()
    links: tuple[Link, ...] = ()

    def __post_init__(self) -> None:
        if type(self.parts) is not tuple or type(self.links) is not tuple:
            raise RewriteRefusal("GRAPH_TYPE")
        if len(self.parts) > MAX_PARTS or len(self.links) > MAX_LINKS:
            raise RewriteRefusal("GRAPH_BOUND")
        checked = _call({"op": "graph", "graph": self._wire()})
        _adopt(self, checked)

    def _wire(self) -> dict[str, Any]:
        return {
            "parts": [_part_wire(part) for part in self.parts],
            "links": [_link_wire(link) for link in self.links],
        }


def _adopt(graph: FiniteACSet, checked: dict[str, Any]) -> None:
    """Take the host's sorted elements and digest; elements are kept by identity."""
    by_part = {part.id: part for part in graph.parts}
    by_link = {link.id: link for link in graph.links}
    object.__setattr__(graph, "parts", tuple(by_part[p["id"]] for p in checked["graph"]["parts"]))
    object.__setattr__(graph, "links", tuple(by_link[l["id"]] for l in checked["graph"]["links"]))
    object.__setattr__(graph, "_digest", checked["digest"])


def _checked_graph(checked: dict[str, Any]) -> FiniteACSet:
    """A graph the host has already checked, built without a second crossing."""
    graph = object.__new__(FiniteACSet)
    object.__setattr__(graph, "parts", tuple(_part(p) for p in checked["graph"]["parts"]))
    object.__setattr__(graph, "links", tuple(_link(l) for l in checked["graph"]["links"]))
    object.__setattr__(graph, "_digest", checked["digest"])
    return graph


@dataclass(frozen=True)
class DpoRule:
    rule_id: str
    left: FiniteACSet
    interface: FiniteACSet
    right: FiniteACSet

    def __post_init__(self) -> None:
        _identifier(self.rule_id)
        if any(type(graph) is not FiniteACSet for graph in (self.left, self.interface, self.right)):
            raise RewriteRefusal("RULE_GRAPH_TYPE")
        checked = _call({"op": "rule", "rule": self._wire()})
        object.__setattr__(self, "_digest", checked["digest"])

    def _wire(self) -> dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "left": self.left._wire(),
            "interface": self.interface._wire(),
            "right": self.right._wire(),
        }


def graph_digest(state: FiniteACSet) -> str:
    """Named Python canonical JSON profile, not RFC 8785 or a semantic digest."""
    if type(state) is not FiniteACSet:
        raise RewriteRefusal("GRAPH_TYPE")
    return state._digest


def rule_digest(rule: DpoRule) -> str:
    """Bind all three graphs and the registered rule identity."""
    if type(rule) is not DpoRule:
        raise RewriteRefusal("RULE_TYPE")
    return rule._digest


@dataclass(frozen=True)
class RewriteResult:
    state: FiniteACSet
    fuel_remaining: int
    before_digest: str
    after_digest: str
    rule_id: str
    part_match: tuple[tuple[str, str], ...]
    link_match: tuple[tuple[str, str], ...]


def _match(value: object) -> dict[str, Any] | None:
    if type(value) is not dict or any(type(key) is not str for key in value):
        return None
    return {key: target if type(target) is str else None for key, target in value.items()}


def _protected(value: object) -> list[Any] | None:
    if type(value) is not frozenset:
        return None
    named = sorted(item for item in value if type(item) is str)
    return named + [None] * (len(value) - len(named))


def apply_registered_rule(
    state: FiniteACSet,
    registry: tuple[DpoRule, ...],
    rule_id: str,
    part_match: dict[str, str],
    link_match: dict[str, str],
    *,
    fuel: int,
    protected_parts: frozenset[str] = frozenset(),
    protected_links: frozenset[str] = frozenset(),
) -> RewriteResult:
    """Execute a restricted DPO step; independent judges own task semantics."""
    if type(state) is not FiniteACSet:
        raise RewriteRefusal("GRAPH_TYPE")
    rules = (
        [rule._wire() if type(rule) is DpoRule else None for rule in registry]
        if type(registry) is tuple
        else None
    )
    answer = _call(
        {
            "op": "apply",
            "state": state._wire(),
            "fuel": fuel if type(fuel) is int and 1 <= fuel <= MAX_FUEL else None,
            "registry": rules,
            "rule_id": rule_id if type(rule_id) is str else None,
            "part_match": _match(part_match),
            "link_match": _match(link_match),
            "protected_parts": _protected(protected_parts),
            "protected_links": _protected(protected_links),
        }
    )
    return RewriteResult(
        _checked_graph(answer["state"]),
        answer["fuel_remaining"],
        answer["before_digest"],
        answer["after_digest"],
        answer["rule_id"],
        tuple((a, b) for a, b in answer["part_match"]),
        tuple((a, b) for a, b in answer["link_match"]),
    )
