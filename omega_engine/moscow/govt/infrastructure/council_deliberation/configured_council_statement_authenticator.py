"""Purpose-scoped statement credentials. AuthorityEffect: None.

HMAC establishes possession of a configured credential at admission, not legal
identity, evidence validity or nonrepudiation. Revocation ordering is local to
this adapter instance; the host owns durable credential provisioning.
"""

from __future__ import annotations

import hmac
import re
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field
from datetime import datetime, timezone
from threading import RLock
from typing import ClassVar

from omega_engine_governance.domain.council_deliberation.council_statement import (
    SignedCouncilStatement,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    canonical_bytes,
    require_identifier,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


@dataclass(frozen=True, slots=True)
class StatementGrant:
    grant_id: str
    principal_id: str
    seat_id: str
    session_id: str
    context_digest: Digest
    expires_at: datetime
    key: bytes = field(repr=False)
    capability: ClassVar[str] = "RECORD_COUNCIL_STATEMENT"

    def __post_init__(self) -> None:
        try:
            for value in (self.grant_id, self.principal_id, self.seat_id, self.session_id):
                require_identifier(value)
            if (type(self.context_digest) is not Digest or type(self.context_digest.value) is not str
                    or re.fullmatch(r"[0-9a-f]{64}", self.context_digest.value) is None):
                raise DomainInvariantError("INVALID_STATEMENT_GRANT")
            if type(self.key) is not bytes or len(self.key) < 32:
                raise DomainInvariantError("INVALID_STATEMENT_GRANT")
            if type(self.expires_at) is not datetime or self.expires_at.utcoffset() is None:
                raise DomainInvariantError("INVALID_STATEMENT_GRANT")
        except (ValueError, TypeError) as exc:
            raise DomainInvariantError("INVALID_STATEMENT_GRANT") from exc


class ConfiguredCouncilStatementAuthenticator:
    def __init__(self, grants: tuple[StatementGrant, ...], *,
                 clock: Callable[[], datetime] = lambda: datetime.now(timezone.utc)) -> None:
        if type(grants) is not tuple or any(type(grant) is not StatementGrant for grant in grants):
            raise DomainInvariantError("INVALID_STATEMENT_GRANTS")
        if not callable(clock):
            raise DomainInvariantError("STATEMENT_CLOCK_INVALID")
        copies = tuple(self._copy_grant(grant) for grant in grants)
        self._grants = {grant.grant_id: grant for grant in copies}
        if len(self._grants) != len(copies):
            raise DomainInvariantError("DUPLICATE_STATEMENT_GRANT")
        self._clock = clock
        self._revoked: set[str] = set()
        self._lock = RLock()

    @staticmethod
    def _copy_grant(grant: StatementGrant) -> StatementGrant:
        grant.__post_init__()
        return StatementGrant(grant.grant_id, grant.principal_id, grant.seat_id, grant.session_id,
                              Digest.sha256(grant.context_digest.value), grant.expires_at, grant.key)

    def _now(self) -> datetime:
        try:
            value = self._clock()
            if type(value) is not datetime or value.utcoffset() is None:
                raise ValueError("An aware host clock is required")
            return value
        except Exception as exc:  # A configured clock can fail independently of the command.
            raise DomainInvariantError("STATEMENT_CLOCK_INVALID") from exc

    def _verify_locked(self, statement: SignedCouncilStatement) -> None:
        if type(statement) is not SignedCouncilStatement:
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")
        statement.__post_init__()
        grant = self._grants.get(statement.grant_id)
        if grant is None or statement.grant_id in self._revoked:
            raise DomainInvariantError("STATEMENT_GRANT_REFUSED")
        if self._now() >= grant.expires_at:
            raise DomainInvariantError("STATEMENT_GRANT_EXPIRED")
        if (statement.principal_id, statement.seat_id, statement.session_id, statement.context_digest) != (
                grant.principal_id, grant.seat_id, grant.session_id, grant.context_digest):
            raise DomainInvariantError("STATEMENT_GRANT_SCOPE_MISMATCH")
        expected = hmac.digest(grant.key, canonical_bytes(statement.signing_payload()), "sha256").hex()
        if not hmac.compare_digest(expected, statement.signature):
            raise DomainInvariantError("STATEMENT_AUTHENTICATION_FAILED")

    @contextmanager
    def authorize(self, statement: SignedCouncilStatement) -> Iterator[None]:
        """The application holds this context through commit or rollback."""
        with self._lock:
            self._verify_locked(statement)
            yield

    def revoke(self, grant_id: str) -> None:
        with self._lock:
            if type(grant_id) is not str or grant_id not in self._grants:
                raise DomainInvariantError("STATEMENT_GRANT_REFUSED")
            self._revoked.add(grant_id)
