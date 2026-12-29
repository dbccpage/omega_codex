from __future__ import annotations

import re
from dataclasses import dataclass, fields
from ..value_objects.identifier import OperationId
from .typed_workflow_support import _DIGEST, _ID, _collection, _identifier, _slot
from .workflow_binding_v1 import WorkflowBindingV1
from .workflow_input_v1 import WorkflowInputV1
from .workflow_node_v1 import WorkflowNodeV1
from ._exact_value import _ExactValue


@dataclass(frozen=True, slots=True, eq=False)
class TypedWorkflowV1(_ExactValue):
    workflow_id: str
    root_node_id: str
    nodes: tuple[WorkflowNodeV1, ...]
    bindings: tuple[WorkflowBindingV1, ...]
    inputs: tuple[WorkflowInputV1, ...]

    def __post_init__(self) -> None:
        from .workflow_binding_v1 import WorkflowBindingV1
        from .workflow_input_v1 import WorkflowInputV1
        from .workflow_node_v1 import WorkflowNodeV1

        _identifier(self.workflow_id)
        _identifier(self.root_node_id)
        _collection(self.nodes, WorkflowNodeV1, 1, 128)
        _collection(self.bindings, WorkflowBindingV1, 0, 127)
        _collection(self.inputs, WorkflowInputV1, 0, 1024)
