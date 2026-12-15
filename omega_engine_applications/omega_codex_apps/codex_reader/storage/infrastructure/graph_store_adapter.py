"""DAG v2 GraphStorePort adapter computing requires/enables and cycle-safe topological prerequisiteChain."""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
from typing import Any

from ..domain.models import GraphSubgraph, StorageError, StorageErrorCode
from ..domain.result import Err, Ok, Result


class DagV2StorageGraphAdapter:
    """In-process GraphStorePort backed by sharded `dag/v2/` JSON files."""

    def __init__(self, v2_root: Path) -> None:
        self._v2_root = Path(v2_root)

    def _load(self) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
        nodes: dict[str, dict[str, Any]] = {}
        edges: dict[str, dict[str, Any]] = {}
        nodes_dir = self._v2_root / "nodes"
        edges_dir = self._v2_root / "edges"
        if nodes_dir.is_dir():
            for f in sorted(nodes_dir.rglob("*.json")):
                obj = json.loads(f.read_text(encoding="utf-8"))
                if isinstance(obj, dict) and obj.get("id"):
                    nodes[str(obj["id"])] = obj
        if edges_dir.is_dir():
            for f in sorted(edges_dir.rglob("*.json")):
                obj = json.loads(f.read_text(encoding="utf-8"))
                if isinstance(obj, dict) and obj.get("edge_id"):
                    edges[str(obj["edge_id"])] = obj
        return nodes, edges

    def query_chain(
        self, node_id: str, include_non_deductive: bool = False
    ) -> Result[GraphSubgraph, StorageError]:
        nodes, edges = self._load()
        if node_id not in nodes:
            return Err(StorageError(StorageErrorCode.NOT_FOUND, f"Unknown node {node_id!r}"))

        requires: list[str] = []
        enables: list[str] = []
        collected_edges: list[dict[str, object]] = []
        for e in edges.values():
            if not include_non_deductive and not e.get("is_deductive", True):
                continue
            if e.get("to_id") == node_id:
                requires.append(str(e["from_id"]))
                collected_edges.append(e)
            if e.get("from_id") == node_id:
                enables.append(str(e["to_id"]))
                collected_edges.append(e)

        # Cycle-safe backward BFS + topological order of prerequisites
        ancestors: set[str] = set()
        queue: deque[str] = deque([node_id])
        in_graph_edges: list[tuple[str, str]] = []
        while queue:
            cur = queue.popleft()
            for e in edges.values():
                if not include_non_deductive and not e.get("is_deductive", True):
                    continue
                if e.get("to_id") == cur:
                    src = str(e["from_id"])
                    in_graph_edges.append((src, cur))
                    if src not in ancestors and src != node_id:
                        ancestors.add(src)
                        queue.append(src)

        sub_nodes = ancestors | {node_id}
        indegree: dict[str, int] = {nid: 0 for nid in sub_nodes}
        adj: dict[str, list[str]] = {nid: [] for nid in sub_nodes}
        for src, dst in set(in_graph_edges):
            if src in sub_nodes and dst in sub_nodes and src != dst:
                adj[src].append(dst)
                indegree[dst] += 1

        ready = sorted(nid for nid, deg in indegree.items() if deg == 0)
        topo: list[str] = []
        while ready:
            cur = ready.pop(0)
            topo.append(cur)
            for nxt in sorted(adj[cur]):
                indegree[nxt] -= 1
                if indegree[nxt] == 0:
                    ready.append(nxt)
                    ready.sort()

        for remaining in sorted(sub_nodes - set(topo)):
            topo.append(remaining)

        return Ok(
            GraphSubgraph(
                root_id=node_id,
                requires=tuple(sorted(set(requires))),
                enables=tuple(sorted(set(enables))),
                prerequisite_chain=tuple(topo),
                edges=tuple(collected_edges),
            )
        )
