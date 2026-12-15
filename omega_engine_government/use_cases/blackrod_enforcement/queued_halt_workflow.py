"""One dispatch, retained intent, and independent queued-task readback. AuthorityEffect: None."""

from __future__ import annotations

import re

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_incident import (
    FINAL_STATUSES,
    QueuedHaltIncident,
)
from omega_engine_governance.domain.blackrod_enforcement.queued_halt_ports import (
    IQueuedHaltAuthorizer,
    IQueuedHaltIncidentStore,
    IQueuedTaskControl,
    ITaskReadback,
)
from omega_engine_governance.domain.blackrod_enforcement.queued_halt_warrant import (
    QueuedHaltRequest,
    canonical_bytes,
)
from omega_engine_governance.domain.blackrod_enforcement.task_observation import (
    TaskObservation,
    observed_cancellation_matches,
    require_queued_target,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


class QueuedHaltWorkflow:
    def __init__(
        self, *, incident_store: IQueuedHaltIncidentStore, authorizer: IQueuedHaltAuthorizer,
        task_control: IQueuedTaskControl, task_readback: ITaskReadback,
    ) -> None:
        self._store = incident_store
        self._authorizer = authorizer
        self._control = task_control
        self._readback = task_readback

    def get_incident(self, request_id: str) -> QueuedHaltIncident:
        """Return retained history without authorization replay or effect reconciliation."""
        if type(request_id) is not str or re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:-]{0,127}", request_id) is None:
            raise DomainInvariantError("INVALID_QUEUED_HALT_REQUEST_ID")
        incident = self._store.get(request_id)
        if incident is None:
            raise DomainInvariantError("QUEUED_HALT_INCIDENT_NOT_FOUND")
        return incident

    def _existing(self, request: QueuedHaltRequest) -> QueuedHaltIncident | None:
        existing = self._store.get(request.request_id)
        if existing is not None:
            if canonical_bytes(existing.request.to_payload()) != canonical_bytes(request.to_payload()):
                raise DomainInvariantError("QUEUED_HALT_REQUEST_CONFLICT")
        return existing

    def execute(self, request: QueuedHaltRequest) -> QueuedHaltIncident:
        if type(request) is not QueuedHaltRequest:
            raise DomainInvariantError("INVALID_QUEUED_HALT_REQUEST")
        existing = self._existing(request)
        if existing is not None:
            return self._reconcile(existing)
        try:
            mandate = self._authorizer.verify(request)
            before = self._readback.read(request.task_id, expected_version=request.expected_version)
            require_queued_target(before, request, mandate)
        except Exception:  # noqa: BLE001 - a concurrent creator may have committed this exact intent
            existing = self._existing(request)
            if existing is not None:
                return self._reconcile(existing)
            raise
        incident, created = self._store.reserve(request, mandate, before)
        if not created:
            return self._reconcile(incident)
        return self._dispatch(incident)

    def _dispatch(self, incident: QueuedHaltIncident) -> QueuedHaltIncident:
        dispatched = False
        try:
            with self._authorizer.authorize_dispatch(incident.request, incident.mandate):
                dispatched = True
                self._control.cancel(incident.request)
        except Exception as exc:  # noqa: BLE001 - effect port can fail after its commit
            if not dispatched and isinstance(exc, DomainInvariantError):
                return self._store.finish(
                    incident.request.request_id, status="REFUSED", after=None,
                    residual_code=exc.code,
                )
            return self._reconcile(incident, failure_code="QUEUED_HALT_DISPATCH_UNCONFIRMED")
        return self._reconcile(incident)

    def _reconcile(
        self, incident: QueuedHaltIncident, *, failure_code: str = "QUEUED_HALT_EFFECT_UNCONFIRMED",
    ) -> QueuedHaltIncident:
        if incident.status in FINAL_STATUSES:
            return incident
        try:
            after = self._readback.read(
                incident.request.task_id, expected_version=incident.request.expected_version,
            )
            if type(after) is not TaskObservation:
                raise DomainInvariantError("INVALID_QUEUED_HALT_OBSERVATION")
        except Exception:  # noqa: BLE001 - readback absence never proves an effect
            return self._store.finish(
                incident.request.request_id, status="UNKNOWN", after=None,
                residual_code="QUEUED_HALT_READBACK_UNAVAILABLE",
            )
        applied = observed_cancellation_matches(incident.before, after, incident.request, incident.mandate)
        return self._store.finish(
            incident.request.request_id, status="OBSERVED_APPLIED" if applied else "UNKNOWN",
            after=after, residual_code="QUEUED_HALT_OBSERVED_APPLIED" if applied else failure_code,
        )
