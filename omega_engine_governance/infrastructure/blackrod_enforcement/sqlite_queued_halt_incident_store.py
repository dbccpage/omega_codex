"""One-attempt intent storage in the existing governance database. AuthorityEffect: None."""

from __future__ import annotations

import json
import sqlite3
from contextlib import contextmanager
from dataclasses import replace
from datetime import datetime, timezone
from pathlib import Path

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_incident import (
    FINAL_STATUSES,
    QueuedHaltIncident,
)
from omega_engine_governance.domain.blackrod_enforcement.queued_halt_warrant import (
    QueuedHaltMandate,
    QueuedHaltRequest,
    canonical_bytes,
    format_time,
)
from omega_engine_governance.domain.blackrod_enforcement.task_observation import TaskObservation
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)


def _json(value) -> str:
    return canonical_bytes(value.to_payload()).decode()


def _payload(value: str) -> dict:
    result = json.loads(value)
    if type(result) is not dict or canonical_bytes(result).decode() != value:
        raise DomainInvariantError("INVALID_STORED_QUEUED_HALT_INCIDENT")
    return result


class SqliteQueuedHaltIncidentStore:
    def __init__(self, database_path: Path) -> None:
        self._path = Path(database_path)
        if not self._path.is_absolute() or not self._path.is_file():
            raise DomainInvariantError("QUEUED_HALT_STORE_UNCONFIGURED")

    @contextmanager
    def _transaction(self):
        if not self._path.is_file():
            raise DomainInvariantError("QUEUED_HALT_STORE_UNCONFIGURED")
        uow = SqliteGovernanceUnitOfWork(str(self._path))
        try:
            with uow:
                yield uow.connection
        finally:
            uow.close()

    @staticmethod
    def _read(connection, request_id: str) -> QueuedHaltIncident | None:
        row = connection.execute(
            "SELECT * FROM queued_halt_incidents WHERE request_id = ?", (request_id,),
        ).fetchone()
        if row is None:
            return None
        try:
            request = QueuedHaltRequest.from_payload(_payload(row["request_json"]))
            incident = QueuedHaltIncident(
                request=request,
                mandate=QueuedHaltMandate.from_payload(_payload(row["mandate_json"])),
                before=TaskObservation.from_payload(_payload(row["before_json"])),
                status=row["status"], revision=row["revision"],
                after=None if row["after_json"] is None else TaskObservation.from_payload(_payload(row["after_json"])),
                residual_code=row["residual_code"],
                created_at=row["created_at"], updated_at=row["updated_at"],
            )
            if (row["request_id"], row["incident_id"], row["request_digest"]) != (
                request.request_id, request.incident_id, request.canonical_digest,
            ):
                raise DomainInvariantError("INVALID_STORED_QUEUED_HALT_INCIDENT")
            return incident
        except (ValueError, TypeError, KeyError, DomainInvariantError) as exc:
            raise DomainInvariantError("INVALID_STORED_QUEUED_HALT_INCIDENT") from exc

    def get(self, request_id: str) -> QueuedHaltIncident | None:
        with self._transaction() as connection:
            return self._read(connection, request_id)

    def reserve(
        self, request: QueuedHaltRequest, mandate: QueuedHaltMandate, before: TaskObservation,
    ) -> tuple[QueuedHaltIncident, bool]:
        with self._transaction() as connection:
            existing = self._read(connection, request.request_id)
            if existing is not None:
                if _json(existing.request) != _json(request):
                    raise DomainInvariantError("QUEUED_HALT_REQUEST_CONFLICT")
                return existing, False
            now = format_time(datetime.now(timezone.utc))
            incident = QueuedHaltIncident(request, mandate, before, "REQUESTED", 1, None,
                                          "QUEUED_HALT_DISPATCH_PENDING", now, now)
            try:
                connection.execute(
                    """INSERT INTO queued_halt_incidents
                    (request_id, incident_id, request_digest, request_json, mandate_json,
                     before_json, status, revision, after_json, residual_code, created_at, updated_at)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                    (request.request_id, request.incident_id, request.canonical_digest,
                     _json(request), _json(mandate), _json(before), incident.status,
                     incident.revision, None, incident.residual_code, now, now),
                )
            except sqlite3.IntegrityError as exc:
                raise DomainInvariantError("QUEUED_HALT_INCIDENT_CONFLICT") from exc
            return incident, True

    def finish(
        self, request_id: str, *, status: str, after: TaskObservation | None, residual_code: str,
    ) -> QueuedHaltIncident:
        with self._transaction() as connection:
            current = self._read(connection, request_id)
            if current is None:
                raise DomainInvariantError("QUEUED_HALT_INCIDENT_NOT_FOUND")
            if current.status in FINAL_STATUSES or (current.status == "UNKNOWN" and status == "REFUSED"):
                return current
            if status not in {"OBSERVED_APPLIED", "UNKNOWN", "REFUSED"}:
                raise DomainInvariantError("INVALID_QUEUED_HALT_DISPOSITION")
            updated = replace(
                current, status=status, after=after, residual_code=residual_code,
                revision=current.revision + 1, updated_at=format_time(datetime.now(timezone.utc)),
            )
            cursor = connection.execute(
                """UPDATE queued_halt_incidents
                SET status = ?, revision = ?, after_json = ?, residual_code = ?, updated_at = ?
                WHERE request_id = ? AND revision = ?""",
                (updated.status, updated.revision, None if after is None else _json(after),
                 updated.residual_code, updated.updated_at, request_id, current.revision),
            )
            if cursor.rowcount != 1:
                raise DomainInvariantError("QUEUED_HALT_INCIDENT_CONFLICT")
            return updated
