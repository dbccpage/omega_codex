from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple
from ..dtos.workflow_edge_dto import WorkflowEdgeDTO
from ..dtos.workflow_node_dto import WorkflowNodeDTO


@dataclass(frozen=True, slots=True)
class ValidateWorkflowsQuery:
    nodes: Tuple[WorkflowNodeDTO, ...]
    edges: Tuple[WorkflowEdgeDTO, ...]
    typed: dict | None = None
