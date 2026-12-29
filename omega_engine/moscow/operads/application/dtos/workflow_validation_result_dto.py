from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple


@dataclass(frozen=True, slots=True)
class WorkflowValidationResultDTO:
    is_valid: bool
    node_count: int
    edge_count: int
    cycles: Tuple[Tuple[str, ...], ...] = ()
    colour_mismatches: Tuple[str, ...] = ()
    orphaned_edges: Tuple[str, ...] = ()
    topological_order: Tuple[str, ...] = ()
    execution_stages: Tuple[Tuple[str, ...], ...] = ()
    duplicate_node_ids: Tuple[str, ...] = ()
    typed_interface: dict | None = None
