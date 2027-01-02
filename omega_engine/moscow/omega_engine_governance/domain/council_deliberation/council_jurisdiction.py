"""Frozen, host-declared council routes and scope; no motion classification. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier

SCHEMA = "oegov-council-jurisdiction-v1"
ROUTE_KINDS = frozenset({"DELEGATION", "ESCALATION", "PEER_REVIEW", "ADVERSARIAL", "ORTHOGONAL"})


def _identifier(value: str) -> None:
    if type(value) is not str or value != value.strip():
        raise DomainInvariantError("INVALID_JURISDICTION_IDENTIFIER")
    Identifier(value)


def _identifiers(values: tuple[str, ...]) -> tuple[str, ...]:
    if type(values) is not tuple or len(values) > 128:
        raise DomainInvariantError("INVALID_JURISDICTION_IDENTIFIERS")
    for value in values:
        _identifier(value)
    if len(set(values)) != len(values):
        raise DomainInvariantError("DUPLICATE_JURISDICTION_IDENTIFIER")
    return tuple(sorted(values))


@dataclass(frozen=True, slots=True)
class CouncilJurisdictionNode:
    council_id: str
    parents: tuple[str, ...] = ()
    can_decide: tuple[str, ...] = ()
    cannot_decide: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        _identifier(self.council_id)
        for name in ("parents", "can_decide", "cannot_decide"):
            object.__setattr__(self, name, _identifiers(getattr(self, name)))
        if set(self.can_decide) & set(self.cannot_decide):
            raise DomainInvariantError("AMBIGUOUS_JURISDICTION_SCOPE")

    def to_payload(self) -> dict:
        return {"council_id": self.council_id, "parents": list(self.parents),
                "can_decide": list(self.can_decide), "cannot_decide": list(self.cannot_decide)}


@dataclass(frozen=True, slots=True)
class CouncilRoute:
    source_council_id: str
    target_council_id: str
    kind: str

    def __post_init__(self) -> None:
        _identifier(self.source_council_id)
        _identifier(self.target_council_id)
        if (type(self.kind) is not str or self.kind not in ROUTE_KINDS
                or self.source_council_id == self.target_council_id):
            raise DomainInvariantError("INVALID_COUNCIL_ROUTE")

    def to_payload(self) -> dict:
        return {"source_council_id": self.source_council_id,
                "target_council_id": self.target_council_id, "kind": self.kind}


def _ancestors(nodes: dict[str, CouncilJurisdictionNode]) -> dict[str, set[str]]:
    if any(parent not in nodes for node in nodes.values() for parent in node.parents):
        raise DomainInvariantError("DANGLING_COUNCIL_PARENT")
    ancestors: dict[str, set[str]] = {}
    pending = dict(nodes)
    while pending:
        ready = [key for key, node in pending.items() if all(parent in ancestors for parent in node.parents)]
        if not ready:
            raise DomainInvariantError("CYCLIC_COUNCIL_PARENTS")
        for key in ready:
            parents = pending.pop(key).parents
            ancestors[key] = set(parents).union(*(ancestors[parent] for parent in parents))
    return ancestors


def _validate_route(route: CouncilRoute, nodes: dict[str, CouncilJurisdictionNode],
                    ancestors: dict[str, set[str]]) -> None:
    source, target = route.source_council_id, route.target_council_id
    if source not in nodes or target not in nodes:
        raise DomainInvariantError("DANGLING_COUNCIL_ROUTE")
    valid = {
        "ESCALATION": target in nodes[source].parents,
        "DELEGATION": source in nodes[target].parents,
        "PEER_REVIEW": target not in ancestors[source] and source not in ancestors[target],
        "ADVERSARIAL": True,
        "ORTHOGONAL": True,
    }
    if not valid[route.kind]:
        raise DomainInvariantError("INVALID_COUNCIL_ROUTE_ORIENTATION")


@dataclass(frozen=True, slots=True)
class CouncilJurisdiction:
    topology_revision: str
    motion_scope: str
    councils: tuple[CouncilJurisdictionNode, ...]
    routes: tuple[CouncilRoute, ...] = ()

    def __post_init__(self) -> None:
        _identifier(self.topology_revision)
        _identifier(self.motion_scope)
        if (type(self.councils) is not tuple or not 1 <= len(self.councils) <= 128
                or any(type(node) is not CouncilJurisdictionNode for node in self.councils)
                or type(self.routes) is not tuple or len(self.routes) > 1024
                or any(type(route) is not CouncilRoute for route in self.routes)):
            raise DomainInvariantError("INVALID_COUNCIL_JURISDICTION")
        self._validate_graph()
        object.__setattr__(self, "councils", tuple(sorted(self.councils, key=lambda node: node.council_id)))
        object.__setattr__(self, "routes", tuple(sorted(self.routes,
            key=lambda route: (route.source_council_id, route.target_council_id, route.kind))))

    def _validate_graph(self) -> None:
        for item in (*self.councils, *self.routes):
            item.__post_init__()
        nodes = {node.council_id: node for node in self.councils}
        if len(nodes) != len(self.councils) or len(set(self.routes)) != len(self.routes):
            raise DomainInvariantError("DUPLICATE_COUNCIL_JURISDICTION_ENTRY")
        ancestors = _ancestors(nodes)
        for route in self.routes:
            _validate_route(route, nodes, ancestors)

    def validate_council(self, council_id: str) -> None:
        if not any(node.council_id == council_id for node in self.councils):
            raise DomainInvariantError("COUNCIL_MISSING_FROM_JURISDICTION")

    def require_decision_scope(self, council_id: str) -> None:
        self.validate_council(council_id)
        node = next(node for node in self.councils if node.council_id == council_id)
        if self.motion_scope not in node.can_decide or self.motion_scope in node.cannot_decide:
            raise DomainInvariantError("MOTION_SCOPE_REQUIRES_ESCALATION")

    def to_payload(self) -> dict:
        return {"schema": SCHEMA, "topology_revision": self.topology_revision,
                "motion_scope": self.motion_scope, "councils": [node.to_payload() for node in self.councils],
                "routes": [route.to_payload() for route in self.routes], "authority_effect": "None"}

    @classmethod
    def from_payload(cls, payload: dict) -> CouncilJurisdiction:
        if (type(payload) is not dict
                or set(payload) != {"schema", "topology_revision", "motion_scope", "councils", "routes", "authority_effect"}
                or payload["schema"] != SCHEMA or payload["authority_effect"] != "None"
                or type(payload["councils"]) is not list or type(payload["routes"]) is not list):
            raise DomainInvariantError("INVALID_COUNCIL_JURISDICTION")
        result = cls(payload["topology_revision"], payload["motion_scope"],
                     tuple(_node_from_payload(node) for node in payload["councils"]),
                     tuple(_route_from_payload(route) for route in payload["routes"]))
        if result.to_payload() != payload:
            raise DomainInvariantError("NONCANONICAL_COUNCIL_JURISDICTION")
        return result


def _node_from_payload(payload: dict) -> CouncilJurisdictionNode:
    if (type(payload) is not dict or set(payload) != {"council_id", "parents", "can_decide", "cannot_decide"}
            or any(type(payload[name]) is not list for name in ("parents", "can_decide", "cannot_decide"))):
        raise DomainInvariantError("INVALID_JURISDICTION_NODE")
    return CouncilJurisdictionNode(payload["council_id"], tuple(payload["parents"]),
                                   tuple(payload["can_decide"]), tuple(payload["cannot_decide"]))


def _route_from_payload(payload: dict) -> CouncilRoute:
    if type(payload) is not dict or set(payload) != {"source_council_id", "target_council_id", "kind"}:
        raise DomainInvariantError("INVALID_COUNCIL_ROUTE")
    return CouncilRoute(**payload)
