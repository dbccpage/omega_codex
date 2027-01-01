from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .task_priority import TaskPriority
    from .task_status import TaskStatus
    from .work_node import WorkNode
    from .task_dag import TaskDag

__all__ = ['TaskPriority', 'TaskStatus', 'WorkNode', 'TaskDag']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'TaskPriority': ('.task_priority', 'TaskPriority'),
    'TaskStatus': ('.task_status', 'TaskStatus'),
    'WorkNode': ('.work_node', 'WorkNode'),
    'TaskDag': ('.task_dag', 'TaskDag'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
