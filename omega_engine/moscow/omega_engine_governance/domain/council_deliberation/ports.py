"""Council Deliberation Domain Ports & Interfaces.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import ContextManager, Protocol

from omega_engine_governance.domain.council_deliberation.action_owner_response import (
    SignedActionOwnerResponse,
)
from omega_engine_governance.domain.council_deliberation.council_statement import (
    SignedCouncilStatement,
)
from omega_engine_governance.domain.council_deliberation.decision import SignedBallot
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.session_directory import SessionPage


class ISessionStore(Protocol):
    """Port for persisting and retrieving DeliberationSession aggregates."""

    def save(self, session: DeliberationSession) -> int:
        """Compare the loaded storage revision and return its successor without changing input.

        Zero inserts a new session; positive revisions update exactly that stored revision.
        The returned revision is provisional until the unit of work commits. After commit,
        callers adopt it or reload before another save. Event versions remain independent.
        """
        ...

    def get(self, session_id: str) -> DeliberationSession | None:
        ...

    def save_follow_up(self, source: DeliberationSession, child: DeliberationSession) -> tuple[int, int]:
        """Pair source review CAS and fresh child insertion; SQL requires the active unit of work.

        Both return values are provisional until that unit commits. In-memory adapters
        publish the pair together, without promising rollback by an external null unit.
        """
        ...

    def list_page(self, *, limit: int = 20, after_session_id: str | None = None) -> SessionPage:
        """Return bounded BINARY-ordered metadata without hydrating decision histories."""
        ...


class IVoteAuthenticator(Protocol):
    """Trusted host adapter; raise on absent, invalid, expired or revoked credentials."""

    def verify(self, ballot: SignedBallot) -> None:
        ...


class IActionOwnerResponseAuthenticator(Protocol):
    """Fresh response authentication held through commit; no vote or execution capability."""

    def authorize(self, response: SignedActionOwnerResponse) -> ContextManager[None]:
        ...


class ICouncilStatementAuthenticator(Protocol):
    """Authenticate statement scope through commit; no vote or execution capability."""

    def authorize(self, statement: SignedCouncilStatement) -> ContextManager[None]:
        ...
