"""Small queued-halt application boundaries. AuthorityEffect: None."""

from contextlib import AbstractContextManager
from typing import Protocol

from .queued_halt_incident import QueuedHaltIncident
from .queued_halt_warrant import QueuedHaltMandate, QueuedHaltRequest
from .task_observation import TaskObservation


class IQueuedHaltAuthorizer(Protocol):
    def verify(self, request: QueuedHaltRequest) -> QueuedHaltMandate: ...

    def authorize_dispatch(
        self, request: QueuedHaltRequest, mandate: QueuedHaltMandate,
    ) -> AbstractContextManager: ...


class IQueuedTaskControl(Protocol):
    def cancel(self, request: QueuedHaltRequest) -> None: ...


class ITaskReadback(Protocol):
    def read(self, task_id: str, *, expected_version: int) -> TaskObservation: ...


class IQueuedHaltIncidentStore(Protocol):
    def get(self, request_id: str) -> QueuedHaltIncident | None: ...

    def reserve(
        self, request: QueuedHaltRequest, mandate: QueuedHaltMandate, before: TaskObservation,
    ) -> tuple[QueuedHaltIncident, bool]: ...

    def finish(
        self, request_id: str, *, status: str, after: TaskObservation | None, residual_code: str,
    ) -> QueuedHaltIncident: ...
