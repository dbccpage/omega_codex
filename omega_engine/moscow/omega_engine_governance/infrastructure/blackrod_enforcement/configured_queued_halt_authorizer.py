"""Host-provisioned queued-halt credentials. AuthorityEffect: None.

HMAC proves possession of a configured key, not human identity or nonrepudiation.
The host owns human delegation mapping, keys and durable revocation provisioning.
The lock orders revocation and dispatch only within this authorizer process;
restart must re-provision revoked grants rather than restore them as active.
"""

from __future__ import annotations

import hmac
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field
from datetime import datetime, timezone
from threading import RLock

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_warrant import (
    QueuedHaltMandate,
    QueuedHaltRequest,
    canonical_bytes,
    format_time,
    parse_time,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


@dataclass(frozen=True, slots=True)
class QueuedHaltGrant:
    mandate: QueuedHaltMandate
    key: bytes = field(repr=False)

    def __post_init__(self) -> None:
        if type(self.mandate) is not QueuedHaltMandate or type(self.key) is not bytes or len(self.key) < 32:
            raise DomainInvariantError("INVALID_QUEUED_HALT_GRANT")
        try:
            self.mandate.__post_init__()
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_QUEUED_HALT_GRANT") from exc


class ConfiguredQueuedHaltAuthorizer:
    def __init__(
        self, grants: tuple[QueuedHaltGrant, ...], *,
        clock: Callable[[], datetime] = lambda: datetime.now(timezone.utc),
    ) -> None:
        if type(grants) is not tuple or any(type(grant) is not QueuedHaltGrant for grant in grants):
            raise DomainInvariantError("INVALID_QUEUED_HALT_GRANTS")
        if not callable(clock):
            raise DomainInvariantError("QUEUED_HALT_CLOCK_INVALID")
        copies = tuple(self._copy_grant(grant) for grant in grants)
        self._grants = {grant.mandate.delegation_id: grant for grant in copies}
        if len(self._grants) != len(copies):
            raise DomainInvariantError("DUPLICATE_QUEUED_HALT_DELEGATION")
        self._clock = clock
        self._revoked: set[str] = set()
        self._lock = RLock()

    @staticmethod
    def _copy_grant(grant: QueuedHaltGrant) -> QueuedHaltGrant:
        grant.__post_init__()
        return QueuedHaltGrant(QueuedHaltMandate.from_payload(grant.mandate.to_payload()), grant.key)

    def _now(self) -> datetime:
        try:
            value = self._clock()
            format_time(value)
            return value
        except Exception as exc:  # The injected clock is a host boundary.
            raise DomainInvariantError("QUEUED_HALT_CLOCK_INVALID") from exc

    @staticmethod
    def _verify_scope(request: QueuedHaltRequest, mandate: QueuedHaltMandate) -> None:
        actual = (request.delegation_digest, request.principal_id, request.task_id,
                  request.expected_version, request.envelope_digest, request.action)
        expected = (mandate.canonical_digest, mandate.principal_id, mandate.task_id,
                    mandate.expected_version, mandate.envelope_digest, mandate.action)
        if actual != expected or parse_time(request.expires_at) > parse_time(mandate.expires_at):
            raise DomainInvariantError("QUEUED_HALT_SCOPE_MISMATCH")

    def _verify_locked(self, request: QueuedHaltRequest) -> QueuedHaltMandate:
        if type(request) is not QueuedHaltRequest:
            raise DomainInvariantError("INVALID_QUEUED_HALT_REQUEST")
        request.__post_init__()
        now = self._now()
        grant = self._grants.get(request.delegation_id)
        if grant is None or request.delegation_id in self._revoked:
            raise DomainInvariantError("QUEUED_HALT_DELEGATION_REFUSED")
        mandate = grant.mandate
        self._verify_scope(request, mandate)
        if now < parse_time(mandate.valid_from):
            raise DomainInvariantError("QUEUED_HALT_NOT_YET_VALID")
        if now >= parse_time(mandate.expires_at) or now >= parse_time(request.expires_at):
            raise DomainInvariantError("QUEUED_HALT_EXPIRED")
        expected = hmac.digest(grant.key, canonical_bytes(request.signing_payload()), "sha256").hex()
        if not hmac.compare_digest(expected, request.signature):
            raise DomainInvariantError("QUEUED_HALT_AUTHENTICATION_FAILED")
        return QueuedHaltMandate.from_payload(mandate.to_payload())

    def verify(self, request: QueuedHaltRequest) -> QueuedHaltMandate:
        with self._lock:
            return self._verify_locked(request)

    @contextmanager
    def authorize_dispatch(
        self, request: QueuedHaltRequest, mandate: QueuedHaltMandate,
    ) -> Iterator[QueuedHaltMandate]:
        """Recheck and hold process-local revocation ordering through the caller's effect."""
        with self._lock:
            current = self._verify_locked(request)
            if type(mandate) is not QueuedHaltMandate:
                raise DomainInvariantError("QUEUED_HALT_MANDATE_CHANGED")
            try:
                mandate.__post_init__()
            except DomainInvariantError as exc:
                raise DomainInvariantError("QUEUED_HALT_MANDATE_CHANGED") from exc
            if current != mandate:
                raise DomainInvariantError("QUEUED_HALT_MANDATE_CHANGED")
            yield current

    def revoke(self, delegation_id: str) -> None:
        with self._lock:
            if type(delegation_id) is not str or delegation_id not in self._grants:
                raise DomainInvariantError("QUEUED_HALT_DELEGATION_REFUSED")
            self._revoked.add(delegation_id)
