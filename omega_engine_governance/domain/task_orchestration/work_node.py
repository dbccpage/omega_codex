"""Work Node Entity for Task Orchestration.

AuthorityEffect: None.
"""

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.entities.entity import Entity
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from .task_priority import TaskPriority
from .task_status import TaskStatus


@dataclass(slots=True, eq=False)
class WorkNode(Entity[Identifier]):
    """Entity representing an execution unit in the task DAG."""

    node_type: str = ""
    priority: TaskPriority = TaskPriority.NORMAL
    status: TaskStatus = TaskStatus.PENDING

    def __init__(self, node_id: str | Identifier, node_type: str, priority: TaskPriority = TaskPriority.NORMAL) -> None:
        self.id = node_id if isinstance(node_id, Identifier) else Identifier(node_id)
        self.node_type = node_type
        self.priority = priority
        self.status = TaskStatus.PENDING
