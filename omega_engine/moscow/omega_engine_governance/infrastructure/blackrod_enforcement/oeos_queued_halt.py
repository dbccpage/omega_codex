"""Concrete queued-only OEOS control and independent store readback. AuthorityEffect: None."""

from __future__ import annotations

from collections.abc import Callable
from datetime import datetime, timezone
from pathlib import Path

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_warrant import (
    QueuedHaltRequest,
    canonical_bytes,
    format_time,
)
from omega_engine_governance.domain.blackrod_enforcement.task_observation import TaskObservation
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_operating_system.application import TaskService
from omega_engine_operating_system.infrastructure import SqliteTaskStore


class OeosQueuedTaskControl:
    def __init__(self, service: TaskService) -> None:
        if type(service) is not TaskService:
            raise DomainInvariantError("QUEUED_HALT_CONTROL_UNCONFIGURED")
        self._service = service

    def cancel(self, request: QueuedHaltRequest) -> None:
        self._service.cancel_queued(
            request.task_id,
            expected_version=request.expected_version,
            expected_envelope_digest=request.envelope_digest,
            request_digest=request.canonical_digest,
        )


class OeosTaskReadback:
    def __init__(
        self, database_path: Path, *,
        clock: Callable[[], datetime] = lambda: datetime.now(timezone.utc),
    ) -> None:
        self._path = Path(database_path)
        self._clock = clock
        self._require_database()

    def _require_database(self) -> None:
        if not self._path.is_absolute() or not self._path.is_file():
            raise DomainInvariantError("QUEUED_HALT_READBACK_UNCONFIGURED")

    def read(self, task_id: str, *, expected_version: int) -> TaskObservation:
        self._require_database()
        if type(expected_version) is not int or not 1 <= expected_version < 10**9:
            raise DomainInvariantError("INVALID_QUEUED_HALT_OBSERVATION")
        with SqliteTaskStore(self._path) as store:
            task = store.load(task_id)
        if task is None:
            raise DomainInvariantError("QUEUED_HALT_TASK_NOT_FOUND")
        prefix = task.events[expected_version - 1] if task.version >= expected_version else None
        event = task.events[expected_version] if task.version > expected_version else None
        return TaskObservation(
            task_id=task.envelope.task_id,
            envelope_digest=task.envelope.canonical_digest,
            repository=task.envelope.repository,
            repository_head_sha=task.envelope.repository_head_sha,
            policy_digest=task.envelope.policy_digest,
            state=task.state.value,
            version=task.version,
            chain_tip=task.chain_tip,
            expected_version=expected_version,
            prefix_tip=None if prefix is None else prefix.event_digest,
            cancellation_event_json=None if event is None else canonical_bytes(event.to_canonical()).decode(),
            observed_at=format_time(self._clock()),
        )
