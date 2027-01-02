"""EXECUTION_STARTED evidence names the operator-input binding the task runs with."""

from __future__ import annotations

from omega_engine_operating_system.application import ExecutionDispositionV1
from omega_engine_operating_system.domain import TaskStateV1
from omega_engine_operating_system.infrastructure import SqliteTaskStore

from .test_task_store_service import Executor, encrypted_input_reference, envelope, service


def _capture_started_evidence(kernel):
    seen = []
    original = kernel._save_transition

    def spy(task, target, *, code, evidence, event_type="TASK_STATE_CHANGED"):
        if code == "EXECUTION_STARTED":
            seen.append(evidence)
        return original(task, target, code=code, evidence=evidence, event_type=event_type)

    kernel._save_transition = spy
    return seen


def test_started_task_evidence_carries_operator_input_version() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        bound = kernel.provide_input("task-001", encrypted_input_reference())
        seen = _capture_started_evidence(kernel)
        kernel.run_next()
        assert len(seen) == 1
        assert seen[0]["operator_input_version"] == bound.operator_input_version
        assert seen[0]["operator_input_version"] is not None


def test_started_task_without_input_records_no_input_version() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        kernel.submit(envelope())
        seen = _capture_started_evidence(kernel)
        kernel.run_next()
        assert len(seen) == 1
        assert "operator_input_version" in seen[0]
        assert seen[0]["operator_input_version"] is None
