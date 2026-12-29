from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple


@dataclass(frozen=True, slots=True)
class WorkflowNodeDTO:
    node_id: str
    operation_id: str
    inputs: Tuple[str, ...]
    outputs: Tuple[str, ...]
    input_colours: Tuple[Tuple[str, str], ...] = ()
    output_colours: Tuple[Tuple[str, str], ...] = ()
