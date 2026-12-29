from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple


@dataclass(frozen=True, slots=True)
class WorkflowEdgeDTO:
    source_node_id: str
    source_output: str
    target_node_id: str
    target_input: str
