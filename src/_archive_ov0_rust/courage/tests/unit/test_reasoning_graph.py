"""Unit tests for anomalon_kernel.courage.bridges.reasoning_graph.

Covers: NodeType, FailureMode, ReasoningNode, ReasoningGraph,
        create_prompt_node, create_begemot_node.
"""
from __future__ import annotations

import dataclasses
import math

import pytest

from anomalon_kernel.courage.bridges.reasoning_graph import (
    FailureMode,
    NodeType,
    ReasoningGraph,
    ReasoningNode,
    create_begemot_node,
    create_prompt_node,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _make_node(
    node_id: str = "n0",
    content: str = "test",
    node_type: NodeType = NodeType.PROMPT,
    parents: tuple[str, ...] = (),
    children: tuple[str, ...] = (),
    l1_obstruction: float = float("nan"),
    failures: tuple[FailureMode, ...] = (),
    metadata: dict | None = None,
) -> ReasoningNode:
    """Convenience factory for test nodes with explicit ids."""
    return ReasoningNode(
        id=node_id,
        content=content,
        node_type=node_type,
        parents=parents,
        children=children,
        l1_obstruction=l1_obstruction,
        failures=failures,
        metadata=metadata if metadata is not None else {},
    )


def _build_linear_graph(n: int = 3, l1: float = 0.0) -> tuple[ReasoningGraph, list[str]]:
    """Build a simple linear DAG: n0 -> n1 -> ... -> n(n-1).

    Returns (graph, list_of_ids).
    """
    g = ReasoningGraph()
    ids = []
    for i in range(n):
        nid = f"n{i}"
        node = _make_node(node_id=nid, content=f"content-{i}", l1_obstruction=l1)
        g.insert(node)
        ids.append(nid)
    for i in range(n - 1):
        g.connect(ids[i], ids[i + 1])
    return g, ids


# ── NodeType enum ─────────────────────────────────────────────────


@pytest.mark.unit
def test_node_type_values():
    """All 4 NodeType members exist with correct string values."""
    assert NodeType.PROMPT == "prompt"
    assert NodeType.BEGEMOT_OUTPUT == "begemot_output"
    assert NodeType.REFINEMENT == "refinement"
    assert NodeType.MERGE == "merge"
    assert len(NodeType) == 4


# ── FailureMode enum ─────────────────────────────────────────────


@pytest.mark.unit
def test_failure_mode_values():
    """All 4 FailureMode members exist with correct string values."""
    assert FailureMode.SEMANTIC_DETACHMENT == "semantic_detachment"
    assert FailureMode.FORMAL_BOUND_VIOLATION == "formal_bound_violation"
    assert FailureMode.PARSE_ERROR == "parse_error"
    assert FailureMode.INCOMPLETE_PROOF == "incomplete_proof"
    assert len(FailureMode) == 4


# ── create_prompt_node ────────────────────────────────────────────


@pytest.mark.unit
def test_create_prompt_node():
    """Creates a root prompt node with no parents and NodeType.PROMPT."""
    node = create_prompt_node("What is 2+2?")
    assert node.content == "What is 2+2?"
    assert node.node_type is NodeType.PROMPT
    assert node.parents == ()
    assert node.children == ()
    assert node.is_root is True
    # id is a non-empty uuid string
    assert isinstance(node.id, str)
    assert len(node.id) > 0


# ── create_begemot_node ──────────────────────────────────────────


@pytest.mark.unit
def test_create_begemot_node():
    """Creates a begemot output node linked to the given parent id."""
    parent_id = "parent-abc"
    node = create_begemot_node("The answer is 4.", parent_id)
    assert node.content == "The answer is 4."
    assert node.node_type is NodeType.BEGEMOT_OUTPUT
    assert node.parents == (parent_id,)
    assert node.children == ()
    assert node.is_root is False


# ── ReasoningNode frozen ─────────────────────────────────────────


@pytest.mark.unit
def test_reasoning_node_is_frozen():
    """Assignment to a frozen dataclass raises FrozenInstanceError."""
    node = _make_node()
    with pytest.raises(dataclasses.FrozenInstanceError):
        node.content = "mutated"  # type: ignore[misc]


# ── ReasoningNode is_leaf / is_root ──────────────────────────────


@pytest.mark.unit
def test_reasoning_node_is_leaf():
    """A node with no children reports is_leaf True."""
    node = _make_node(children=())
    assert node.is_leaf is True

    node_with_children = _make_node(children=("c1",))
    assert node_with_children.is_leaf is False


@pytest.mark.unit
def test_reasoning_node_is_root():
    """A node with no parents reports is_root True."""
    node = _make_node(parents=())
    assert node.is_root is True

    node_with_parents = _make_node(parents=("p1",))
    assert node_with_parents.is_root is False


# ── Graph insert / get ───────────────────────────────────────────


@pytest.mark.unit
def test_graph_insert_and_get():
    """Insert a node and retrieve it by id."""
    g = ReasoningGraph()
    node = _make_node(node_id="abc")
    returned_id = g.insert(node)
    assert returned_id == "abc"

    retrieved = g.get("abc")
    assert retrieved is not None
    assert retrieved.id == "abc"
    assert retrieved.content == node.content

    # Missing id returns None.
    assert g.get("nonexistent") is None


# ── Graph node_count ─────────────────────────────────────────────


@pytest.mark.unit
def test_graph_node_count():
    """node_count reflects the number of inserted nodes."""
    g = ReasoningGraph()
    assert g.node_count == 0

    g.insert(_make_node(node_id="a"))
    assert g.node_count == 1

    g.insert(_make_node(node_id="b"))
    assert g.node_count == 2


# ── Graph edge_count ─────────────────────────────────────────────


@pytest.mark.unit
def test_graph_edge_count():
    """edge_count sums children links across all nodes after connect."""
    g, ids = _build_linear_graph(3)
    # n0->n1, n1->n2: 2 edges
    assert g.edge_count == 2


# ── Graph connect ────────────────────────────────────────────────


@pytest.mark.unit
def test_graph_connect():
    """connect creates bidirectional parent/child links."""
    g = ReasoningGraph()
    parent = _make_node(node_id="p")
    child = _make_node(node_id="c")
    g.insert(parent)
    g.insert(child)

    g.connect("p", "c")

    p_node = g.get("p")
    c_node = g.get("c")
    assert p_node is not None
    assert c_node is not None
    assert "c" in p_node.children
    assert "p" in c_node.parents


# ── Graph connect cycle detection ────────────────────────────────


@pytest.mark.unit
def test_graph_connect_cycle_detection():
    """connect raises ValueError when the edge would create a cycle."""
    g, ids = _build_linear_graph(3)
    # n0 -> n1 -> n2; connecting n2 -> n0 would create a cycle.
    with pytest.raises(ValueError, match="cycle"):
        g.connect(ids[2], ids[0])


# ── Graph self-loop detection ────────────────────────────────────


@pytest.mark.unit
def test_graph_self_loop_detection():
    """would_create_cycle returns True for a self-loop."""
    g = ReasoningGraph()
    g.insert(_make_node(node_id="x"))
    assert g.would_create_cycle("x", "x") is True

    # Also verify connect raises for a self-loop.
    with pytest.raises(ValueError, match="cycle"):
        g.connect("x", "x")


# ── Graph has_cycles (false for DAG) ─────────────────────────────


@pytest.mark.unit
def test_graph_has_cycles_false():
    """A properly constructed DAG has no cycles."""
    g, _ = _build_linear_graph(4)
    assert g.has_cycles() is False

    # Empty graph.
    assert ReasoningGraph().has_cycles() is False


# ── Graph topological_order ──────────────────────────────────────


@pytest.mark.unit
def test_graph_topological_order():
    """topological_order returns a valid ordering for a DAG."""
    g, ids = _build_linear_graph(4)
    order = g.topological_order()
    assert len(order) == 4
    # For a linear chain, order must be n0, n1, n2, n3.
    for i, nid in enumerate(ids):
        assert order.index(nid) == i


# ── Graph topological_order cycle error ──────────────────────────


@pytest.mark.unit
def test_graph_topological_order_cycle_error():
    """topological_order raises ValueError when a cycle exists.

    We bypass connect's cycle guard by directly injecting nodes
    with children that form a cycle: a -> b -> c -> a.
    """
    g = ReasoningGraph()
    g._nodes["a"] = _make_node(node_id="a", children=("b",))
    g._nodes["b"] = _make_node(node_id="b", children=("c",))
    g._nodes["c"] = _make_node(node_id="c", children=("a",))

    assert g.has_cycles() is True
    with pytest.raises(ValueError, match="cycle"):
        g.topological_order()


# ── Graph leaf_nodes ─────────────────────────────────────────────


@pytest.mark.unit
def test_graph_leaf_nodes():
    """leaf_nodes returns ids of nodes with no children."""
    g, ids = _build_linear_graph(3)
    leaves = g.leaf_nodes()
    # Only the last node in the chain is a leaf.
    assert ids[-1] in leaves
    assert ids[0] not in leaves
    assert ids[1] not in leaves


# ── Graph root_nodes ─────────────────────────────────────────────


@pytest.mark.unit
def test_graph_root_nodes():
    """root_nodes returns ids of nodes with no parents."""
    g, ids = _build_linear_graph(3)
    roots = g.root_nodes()
    # Only the first node in the chain is a root.
    assert ids[0] in roots
    assert ids[1] not in roots
    assert ids[2] not in roots


# ── Graph prune_by_threshold ─────────────────────────────────────


@pytest.mark.unit
def test_graph_prune_by_threshold():
    """Nodes with l1 >= threshold or NaN are removed."""
    g = ReasoningGraph()
    g.insert(_make_node(node_id="good", l1_obstruction=0.1))
    g.insert(_make_node(node_id="bad", l1_obstruction=0.9))
    g.insert(_make_node(node_id="nan_node", l1_obstruction=float("nan")))
    g.insert(_make_node(node_id="borderline", l1_obstruction=0.5))

    g.prune_by_threshold(0.5)

    assert g.get("good") is not None
    assert g.get("bad") is None
    assert g.get("nan_node") is None
    assert g.get("borderline") is None  # >= 0.5 is pruned
    assert g.node_count == 1


# ── Graph prune cleans dangling refs ─────────────────────────────


@pytest.mark.unit
def test_graph_prune_cleans_dangling_refs():
    """After pruning, parent/child references to removed nodes are cleaned."""
    g = ReasoningGraph()
    g.insert(_make_node(node_id="root", l1_obstruction=0.0))
    g.insert(_make_node(node_id="mid", l1_obstruction=0.0))
    g.insert(_make_node(node_id="leaf", l1_obstruction=0.9))
    g.connect("root", "mid")
    g.connect("mid", "leaf")

    # Before prune, mid has child "leaf".
    assert "leaf" in g.get("mid").children

    g.prune_by_threshold(0.5)

    # leaf is gone.
    assert g.get("leaf") is None
    # mid's children no longer reference "leaf".
    mid = g.get("mid")
    assert mid is not None
    assert "leaf" not in mid.children
    # mid is now a leaf itself.
    assert mid.is_leaf is True


# ── Graph beam_select ────────────────────────────────────────────


@pytest.mark.unit
def test_graph_beam_select():
    """beam_select returns top-k node ids by ascending L1."""
    g = ReasoningGraph()
    g.insert(_make_node(node_id="a", l1_obstruction=0.5))
    g.insert(_make_node(node_id="b", l1_obstruction=0.1))
    g.insert(_make_node(node_id="c", l1_obstruction=0.3))

    result = g.beam_select(2)
    assert len(result) == 2
    assert result[0] == "b"  # lowest
    assert result[1] == "c"  # second lowest


@pytest.mark.unit
def test_graph_beam_select_nan_last():
    """NaN-scored nodes sort after all finite-scored nodes."""
    g = ReasoningGraph()
    g.insert(_make_node(node_id="finite", l1_obstruction=0.5))
    g.insert(_make_node(node_id="nan1", l1_obstruction=float("nan")))
    g.insert(_make_node(node_id="low", l1_obstruction=0.1))

    result = g.beam_select(3)
    assert result[0] == "low"
    assert result[1] == "finite"
    # NaN node is last.
    assert result[2] == "nan1"


# ── Graph frontier ───────────────────────────────────────────────


@pytest.mark.unit
def test_graph_frontier():
    """frontier returns leaf nodes sorted by ascending L1."""
    g = ReasoningGraph()
    root = _make_node(node_id="root", l1_obstruction=0.0)
    leaf_a = _make_node(node_id="la", l1_obstruction=0.7)
    leaf_b = _make_node(node_id="lb", l1_obstruction=0.2)
    leaf_c = _make_node(node_id="lc", l1_obstruction=0.5)
    g.insert(root)
    g.insert(leaf_a)
    g.insert(leaf_b)
    g.insert(leaf_c)
    g.connect("root", "la")
    g.connect("root", "lb")
    g.connect("root", "lc")

    frontier = g.frontier()
    assert frontier == ["lb", "lc", "la"]


# ── Graph has_zero_obstruction_path ──────────────────────────────


@pytest.mark.unit
def test_graph_has_zero_obstruction_path_true():
    """Returns True when a root-to-leaf path with all l1 == 0.0 exists."""
    g, _ = _build_linear_graph(3, l1=0.0)
    assert g.has_zero_obstruction_path() is True


@pytest.mark.unit
def test_graph_has_zero_obstruction_path_false():
    """Returns False when no root-to-leaf all-zero path exists."""
    g = ReasoningGraph()
    g.insert(_make_node(node_id="r", l1_obstruction=0.0))
    g.insert(_make_node(node_id="m", l1_obstruction=0.5))  # blocks the path
    g.insert(_make_node(node_id="l", l1_obstruction=0.0))
    g.connect("r", "m")
    g.connect("m", "l")

    assert g.has_zero_obstruction_path() is False

    # Also false when root itself is non-zero.
    g2 = ReasoningGraph()
    g2.insert(_make_node(node_id="r", l1_obstruction=0.1))
    assert g2.has_zero_obstruction_path() is False


# ── Graph metrics ────────────────────────────────────────────────


@pytest.mark.unit
def test_graph_metrics():
    """metrics returns correct node_count, edge_count, and depth."""
    g, ids = _build_linear_graph(4, l1=0.0)
    m = g.metrics()

    assert m["node_count"] == 4
    assert m["edge_count"] == 3  # 3 edges in a 4-node chain
    assert m["depth"] == 4       # longest path length
    assert m["beam_width"] == 1  # one leaf
    assert m["best_l1"] == 0.0
    assert m["zero_obstruction_paths"] == 1
    assert m["branch_points"] == 0  # no node has > 1 child


# ── Graph to_dict / from_dict roundtrip ──────────────────────────


@pytest.mark.unit
def test_graph_to_dict_roundtrip():
    """to_dict -> from_dict preserves graph structure losslessly."""
    g = ReasoningGraph()
    g.insert(_make_node(
        node_id="r",
        content="root prompt",
        node_type=NodeType.PROMPT,
        l1_obstruction=0.0,
        failures=(FailureMode.PARSE_ERROR,),
        metadata={"key": "value"},
    ))
    g.insert(_make_node(
        node_id="c",
        content="child output",
        node_type=NodeType.BEGEMOT_OUTPUT,
        l1_obstruction=0.42,
    ))
    g.connect("r", "c")

    data = g.to_dict()
    g2 = ReasoningGraph.from_dict(data)

    assert g2.node_count == g.node_count
    assert g2.edge_count == g.edge_count

    r = g2.get("r")
    assert r is not None
    assert r.content == "root prompt"
    assert r.node_type is NodeType.PROMPT
    assert r.l1_obstruction == 0.0
    assert FailureMode.PARSE_ERROR in r.failures
    assert r.metadata == {"key": "value"}
    assert "c" in r.children

    c = g2.get("c")
    assert c is not None
    assert c.content == "child output"
    assert c.node_type is NodeType.BEGEMOT_OUTPUT
    assert c.l1_obstruction == pytest.approx(0.42)
    assert "r" in c.parents


# ── Graph to_dict NaN as None ────────────────────────────────────


@pytest.mark.unit
def test_graph_to_dict_nan_as_none():
    """NaN l1_obstruction is serialized as None in the dict."""
    g = ReasoningGraph()
    g.insert(_make_node(node_id="x", l1_obstruction=float("nan")))

    data = g.to_dict()
    node_data = data["nodes"][0]
    assert node_data["l1_obstruction"] is None


# ── Graph from_dict None as NaN ──────────────────────────────────


@pytest.mark.unit
def test_graph_from_dict_none_as_nan():
    """None in serialized dict is deserialized as NaN."""
    data = {
        "nodes": [
            {
                "id": "y",
                "content": "some content",
                "node_type": "prompt",
                "parents": [],
                "children": [],
                "l1_obstruction": None,
                "failures": [],
                "metadata": {},
            }
        ]
    }
    g = ReasoningGraph.from_dict(data)
    node = g.get("y")
    assert node is not None
    assert math.isnan(node.l1_obstruction)
