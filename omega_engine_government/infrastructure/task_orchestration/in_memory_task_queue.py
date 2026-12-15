from __future__ import annotations

from dataclasses import dataclass, field

from omega_engine_governance.domain.task_orchestration.task_dag import TaskDag


@dataclass(slots=True)
class InMemoryTaskQueue:
    _dags: dict[str, TaskDag] = field(default_factory=dict)

    def enqueue(self, dag: TaskDag) -> None:
        self._dags[dag.id.value] = dag

    def get(self, dag_id: str) -> TaskDag | None:
        return self._dags.get(dag_id)
