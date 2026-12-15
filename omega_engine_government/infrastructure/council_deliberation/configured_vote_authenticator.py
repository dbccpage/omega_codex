"""Local symmetric credentials provisioned by a trusted host. AuthorityEffect: None.

No keys or grants are accepted from a vote request or persisted in session storage.
HMAC authenticates possession of a configured credential, not a legal identity or
third-party nonrepudiation. The host must protect keys and provision/revoke grants.
"""

from __future__ import annotations

import hmac
from collections.abc import Callable
from dataclasses import dataclass, field
from datetime import datetime, timezone

from omega_engine_governance.domain.council_deliberation.decision import (
    SignedBallot,
    canonical_bytes,
    require_identifier,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


@dataclass(frozen=True, slots=True)
class SeatGrant:
    grant_id: str
    principal_id: str
    seat_id: str
    session_id: str
    context_digest: Digest
    expires_at: datetime
    key: bytes = field(repr=False)

    def __post_init__(self) -> None:
        for value in (self.grant_id, self.principal_id, self.seat_id, self.session_id):
            require_identifier(value)
        if type(self.context_digest) is not Digest:
            raise DomainInvariantError("INVALID_GRANT_CONTEXT")
        Digest.sha256(self.context_digest)
        if type(self.key) is not bytes or len(self.key) < 32:
            raise DomainInvariantError("INVALID_GRANT_KEY")
        if type(self.expires_at) is not datetime or self.expires_at.utcoffset() is None:
            raise DomainInvariantError("INVALID_GRANT_EXPIRY")


class ConfiguredVoteAuthenticator:
    def __init__(
        self,
        grants: tuple[SeatGrant, ...],
        *,
        clock: Callable[[], datetime] = lambda: datetime.now(timezone.utc),
    ) -> None:
        if type(grants) is not tuple or any(type(grant) is not SeatGrant for grant in grants):
            raise DomainInvariantError("INVALID_GRANTS")
        self._grants = {grant.grant_id: grant for grant in grants}
        if len(self._grants) != len(grants):
            raise DomainInvariantError("DUPLICATE_GRANT")
        self._clock = clock
        self._revoked: set[str] = set()

    def revoke(self, grant_id: str) -> None:
        """Host operation; revoked grants cannot admit votes or support later ratification."""
        self._revoked.add(grant_id)

    def verify(self, ballot: SignedBallot) -> None:
        grant = self._grants.get(ballot.grant_id)
        if grant is None or ballot.grant_id in self._revoked:
            raise DomainInvariantError("VOTE_GRANT_REFUSED")
        now = self._clock()
        if now.utcoffset() is None or now >= grant.expires_at:
            raise DomainInvariantError("VOTE_GRANT_EXPIRED")
        if (ballot.principal_id, ballot.seat_id, ballot.session_id, ballot.context_digest) != (
            grant.principal_id,
            grant.seat_id,
            grant.session_id,
            grant.context_digest,
        ):
            raise DomainInvariantError("VOTE_GRANT_SCOPE_MISMATCH")
        expected = hmac.digest(grant.key, canonical_bytes(ballot.signing_payload()), "sha256").hex()
        if not hmac.compare_digest(expected, ballot.signature):
            raise DomainInvariantError("VOTE_AUTHENTICATION_FAILED")
