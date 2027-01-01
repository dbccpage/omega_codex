"""Pure-Python ReasoningNode/ReasoningGraph for graph-based reasoning search.

Mirrors the Rust ``reasoning_graph.rs`` API so that ``run_omega.py`` can build,
score, prune, and query the reasoning DAG without requiring the compiled Rust
extension.

Sprint 301 — STORY-301-004
"""

from __future__ import annotations

import uuid
from dataclasses import dataclass, field
from enum import Enum
from typing import Any

# ---------------------------------------------------------------------------
# Enums
# ---------------------------------------------------------------------------


class NodeType(str, Enum):
    """Classification of reasoning graph nodes."""

    PROMPT = "prompt"
    BEGEMOT_OUTPUT = "begemot_output"
    REFINEMENT = "refinement"
    MERGE = "merge"


class FailureMode(str, Enum):
    """Failure modes detected during scoring or validation."""

    SEMANTIC_DETACHMENT = "semantic_detachment"
    FORMAL_BOUND_VIOLATION = "formal_bound_violation"
    PARSE_ERROR = "parse_error"
    INCOMPLETE_PROOF = "incomplete_proof"


# ---------------------------------------------------------------------------
# ReasoningNode
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class ReasoningNode:
    """A single node in the reasoning graph.

    Frozen so nodes are hashable and immutable after creation.  Mutation
    happens through ``ReasoningGraph`` methods which replace the stored node.
    """

    id: str
    content: str
    node_type: NodeType
    parents: tuple[str, ...] = ()
    children: tuple[str, ...] = ()
    l1_obstruction: float = float("nan")
    failures: tuple[FailureMode, ...] = ()
    metadata: dict[str, str] = field(default_factory=dict)

    # -- convenience ----------------------------------------------------------

    @property
    def is_leaf(self) -> bool:
        return len(self.children) == 0

    @property
    def is_root(self) -> bool:
        return len(self.parents) == 0


# ---------------------------------------------------------------------------
# Factory functions
# ---------------------------------------------------------------------------


def create_prompt_node(content: str) -> ReasoningNode:
    """Create a root prompt node."""
    return ReasoningNode(
        id=str(uuid.uuid4()),
        content=content,
        node_type=NodeType.PROMPT,
    )


def create_begemot_node(content: str, parent_id: str) -> ReasoningNode:
    """Create a begemot output node linked to *parent_id*."""
    return ReasoningNode(
        id=str(uuid.uuid4()),
        content=content,
        node_type=NodeType.BEGEMOT_OUTPUT,
        parents=(parent_id,),
    )


# ---------------------------------------------------------------------------
# ReasoningGraph
# ---------------------------------------------------------------------------


class ReasoningGraph:
    """A directed acyclic graph of :class:`ReasoningNode` instances.

    Mutable container.  Individual nodes are replaced on mutation (since
    ``ReasoningNode`` is frozen).
    """

    def __init__(self) -> None:
        self._nodes: dict[str, ReasoningNode] = {}

    # -- mutators -------------------------------------------------------------

    def insert(self, node: ReasoningNode) -> str:
        """Insert *node* and return its id."""
        self._nodes[node.id] = node
        return node.id

    def would_create_cycle(self, parent_id: str, child_id: str) -> bool:
        """Return True if adding edge parent->child would create a cycle.

        Uses DFS reachability: a cycle exists iff *parent_id* is reachable
        from *child_id* via existing edges (i.e. child can already reach
        parent), or *parent_id == child_id* (self-loop).
        """
        if parent_id == child_id:
            return True
        # DFS from child following children edges — if we reach parent, cycle.
        visited: set[str] = set()
        stack = [child_id]
        while stack:
            nid = stack.pop()
            if nid == parent_id:
                return True
            if nid in visited:
                continue
            visited.add(nid)
            node = self._nodes.get(nid)
            if node is not None:
                stack.extend(node.children)
        return False

    def has_cycles(self) -> bool:
        """Post-hoc validation: return True if the graph contains any cycle.

        Uses Kahn's algorithm (topological sort).  If the sort cannot
        consume all nodes, a cycle exists.
        """
        if not self._nodes:
            return False
        in_degree: dict[str, int] = dict.fromkeys(self._nodes, 0)
        for node in self._nodes.values():
            for cid in node.children:
                if cid in in_degree:
                    in_degree[cid] += 1
        queue = [nid for nid, d in in_degree.items() if d == 0]
        visited_count = 0
        while queue:
            nid = queue.pop()
            visited_count += 1
            node = self._nodes.get(nid)
            if node is not None:
                for cid in node.children:
                    if cid in in_degree:
                        in_degree[cid] -= 1
                        if in_degree[cid] == 0:
                            queue.append(cid)
        return visited_count != len(self._nodes)

    def topological_order(self) -> list[str]:
        """Return node ids in topological order.

        Raises ``ValueError`` if the graph contains a cycle.
        """
        if not self._nodes:
            return []
        in_degree: dict[str, int] = dict.fromkeys(self._nodes, 0)
        for node in self._nodes.values():
            for cid in node.children:
                if cid in in_degree:
                    in_degree[cid] += 1
        queue = [nid for nid, d in in_degree.items() if d == 0]
        order: list[str] = []
        while queue:
            nid = queue.pop(0)
            order.append(nid)
            node = self._nodes.get(nid)
            if node is not None:
                for cid in node.children:
                    if cid in in_degree:
                        in_degree[cid] -= 1
                        if in_degree[cid] == 0:
                            queue.append(cid)
        if len(order) != len(self._nodes):
            raise ValueError("Graph contains a cycle; topological order undefined")
        return order

    def connect(self, parent_id: str, child_id: str) -> None:
        """Create a directed edge *parent* -> *child*.

        Raises ``ValueError`` if the edge would create a cycle.
        """
        if self.would_create_cycle(parent_id, child_id):
            raise ValueError(
                f"Cannot connect {parent_id!r} -> {child_id!r}: would create a cycle"
            )
        p = self._nodes.get(parent_id)
        c = self._nodes.get(child_id)
        if p is not None and child_id not in p.children:
            self._nodes[parent_id] = ReasoningNode(
                id=p.id,
                content=p.content,
                node_type=p.node_type,
                parents=p.parents,
                children=(*p.children, child_id),
                l1_obstruction=p.l1_obstruction,
                failures=p.failures,
                metadata=p.metadata,
            )
        if c is not None and parent_id not in c.parents:
            self._nodes[child_id] = ReasoningNode(
                id=c.id,
                content=c.content,
                node_type=c.node_type,
                parents=(*c.parents, parent_id),
                children=c.children,
                l1_obstruction=c.l1_obstruction,
                failures=c.failures,
                metadata=c.metadata,
            )

    def _replace_node(self, node_id: str, **kwargs: Any) -> None:
        """Replace a node with updated fields (internal helper)."""
        old = self._nodes.get(node_id)
        if old is None:
            return
        fields = {
            "id": old.id,
            "content": old.content,
            "node_type": old.node_type,
            "parents": old.parents,
            "children": old.children,
            "l1_obstruction": old.l1_obstruction,
            "failures": old.failures,
            "metadata": old.metadata,
        }
        fields.update(kwargs)
        self._nodes[node_id] = ReasoningNode(**fields)

    # -- queries --------------------------------------------------------------

    def get(self, node_id: str) -> ReasoningNode | None:
        return self._nodes.get(node_id)

    @property
    def node_count(self) -> int:
        return len(self._nodes)

    @property
    def edge_count(self) -> int:
        return sum(len(n.children) for n in self._nodes.values())

    def leaf_nodes(self) -> list[str]:
        return [n.id for n in self._nodes.values() if n.is_leaf]

    def root_nodes(self) -> list[str]:
        return [n.id for n in self._nodes.values() if n.is_root]

    def all_ids(self) -> list[str]:
        return list(self._nodes.keys())

    # -- beam search + pruning (STORY-301-002 mirror) -------------------------

    def prune_by_threshold(self, max_l1: float) -> None:
        """Remove nodes with ``l1_obstruction >= max_l1`` or NaN."""
        import math

        to_remove = {
            nid
            for nid, n in self._nodes.items()
            if n.l1_obstruction >= max_l1 or math.isnan(n.l1_obstruction)
        }
        for nid in to_remove:
            del self._nodes[nid]
        # Clean dangling references.
        for nid in list(self._nodes):
            node = self._nodes[nid]
            new_parents = tuple(p for p in node.parents if p not in to_remove)
            new_children = tuple(c for c in node.children if c not in to_remove)
            if new_parents != node.parents or new_children != node.children:
                self._replace_node(nid, parents=new_parents, children=new_children)

    def beam_select(self, k: int) -> list[str]:
        """Return top-*k* node ids ordered by ascending L1 (best first).

        NaN-scored nodes sort last.
        """
        import math

        items = [
            (n.id, n.l1_obstruction if not math.isnan(n.l1_obstruction) else float("inf"))
            for n in self._nodes.values()
        ]
        items.sort(key=lambda t: t[1])
        return [nid for nid, _ in items[:k]]

    def frontier(self) -> list[str]:
        """Leaf nodes sorted by ascending L1."""
        import math

        leaves = [
            (n.id, n.l1_obstruction if not math.isnan(n.l1_obstruction) else float("inf"))
            for n in self._nodes.values()
            if n.is_leaf
        ]
        leaves.sort(key=lambda t: t[1])
        return [nid for nid, _ in leaves]

    def has_zero_obstruction_path(self) -> bool:
        """True if any root-to-leaf path has all nodes with l1 == 0.0."""
        for root_id in self.root_nodes():
            if self._dfs_zero(root_id):
                return True
        return False

    def _dfs_zero(self, node_id: str) -> bool:
        node = self._nodes.get(node_id)
        if node is None:
            return False
        if node.l1_obstruction != 0.0:
            return False
        if node.is_leaf:
            return True
        return any(self._dfs_zero(cid) for cid in node.children)

    # -- scoring (STORY-301-003 mirror) ---------------------------------------

    def score_node(self, node_id: str) -> None:
        """L1 scoring via formal CoboundaryNorm types (pure Python).

        Builds a ``FinitePoset`` from non-empty content lines.  Each
        line's byte-length is normalised to [0,1] and assigned as a
        ``Section``.  The coboundary defect is computed via
        ``CoboundaryNorm.compute_l1_rigidity`` then normalised to
        per-bond density.  Empty content receives l1 = 1.0 + ParseError.
        """
        from anomalon_kernel.courage.bridges.coboundary_norm import (
            CoboundaryNorm,
            FinitePoset,
            Section,
        )

        node = self._nodes.get(node_id)
        if node is None:
            return

        lines = [ln for ln in node.content.splitlines() if ln.strip()]

        if not lines:
            self._replace_node(
                node_id,
                l1_obstruction=1.0,
                failures=(
                    *node.failures,
                    FailureMode.PARSE_ERROR,
                ) if FailureMode.PARSE_ERROR not in node.failures else node.failures,
            )
            return

        max_len = max(len(ln) for ln in lines) or 1

        # Build FinitePoset: nodes are line labels, edges are consecutive pairs.
        node_labels = tuple(f"L{i}" for i in range(len(lines)))
        covering_edges = tuple(
            (f"L{i}", f"L{i+1}") for i in range(len(lines) - 1)
        )
        poset = FinitePoset(nodes=node_labels, covering_edges=covering_edges)

        # Build Section: normalised byte-lengths.
        section_values = {f"L{i}": len(ln) / max_len for i, ln in enumerate(lines)}
        section = Section(values=section_values)

        # Formal L1 rigidity + per-bond density.
        total_defect = CoboundaryNorm.compute_l1_rigidity(poset, section)
        density = CoboundaryNorm.per_bond_density(poset, total_defect)

        self._replace_node(node_id, l1_obstruction=density)

    def score_all_nodes(self) -> None:
        """Score every node in the graph."""
        for nid in list(self._nodes):
            self.score_node(nid)

    # -- metrics (STORY-301-007) ----------------------------------------------

    def metrics(self) -> dict[str, Any]:
        """Summary metrics for the graph."""
        import math

        finite_l1 = [
            n.l1_obstruction
            for n in self._nodes.values()
            if not math.isnan(n.l1_obstruction)
        ]

        return {
            "node_count": self.node_count,
            "edge_count": self.edge_count,
            "branch_points": sum(
                1 for n in self._nodes.values() if len(n.children) > 1
            ),
            "beam_width": len(self.leaf_nodes()),
            "best_l1": min(finite_l1) if finite_l1 else float("nan"),
            "depth": self._max_depth(),
            "zero_obstruction_paths": self._count_zero_paths(),
        }

    def _max_depth(self) -> int:
        return max((self._depth_from(r) for r in self.root_nodes()), default=0)

    def _depth_from(self, node_id: str) -> int:
        node = self._nodes.get(node_id)
        if node is None:
            return 0
        if node.is_leaf:
            return 1
        return 1 + max((self._depth_from(c) for c in node.children), default=0)

    def _count_zero_paths(self) -> int:
        return sum(self._count_zero_from(r) for r in self.root_nodes())

    def _count_zero_from(self, node_id: str) -> int:
        node = self._nodes.get(node_id)
        if node is None or node.l1_obstruction != 0.0:
            return 0
        if node.is_leaf:
            return 1
        return sum(self._count_zero_from(c) for c in node.children)

    # -- serialization --------------------------------------------------------

    def to_dict(self) -> dict[str, Any]:
        """Serialize the graph to a plain dict (JSON-safe)."""
        import math

        nodes = []
        for n in self._nodes.values():
            nodes.append({
                "id": n.id,
                "content": n.content,
                "node_type": n.node_type.value,
                "parents": list(n.parents),
                "children": list(n.children),
                "l1_obstruction": None if math.isnan(n.l1_obstruction) else n.l1_obstruction,
                "failures": [f.value for f in n.failures],
                "metadata": dict(n.metadata),
            })
        return {"nodes": nodes}

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> ReasoningGraph:
        """Deserialize from a dict produced by :meth:`to_dict`."""

        g = cls()
        for nd in data.get("nodes", []):
            l1 = nd.get("l1_obstruction")
            node = ReasoningNode(
                id=nd["id"],
                content=nd["content"],
                node_type=NodeType(nd["node_type"]),
                parents=tuple(nd.get("parents", ())),
                children=tuple(nd.get("children", ())),
                l1_obstruction=float("nan") if l1 is None else float(l1),
                failures=tuple(FailureMode(f) for f in nd.get("failures", ())),
                metadata=nd.get("metadata", {}),
            )
            g._nodes[node.id] = node
        return g
