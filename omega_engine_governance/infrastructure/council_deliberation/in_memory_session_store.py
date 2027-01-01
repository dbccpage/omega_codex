from __future__ import annotations

from _thread import LockType
from copy import deepcopy
from dataclasses import dataclass, field
from threading import Lock

from omega_engine_governance.domain.council_deliberation.action_follow_up import (
    validate_follow_up_pair,
)
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
    validate_storage_revision,
)
from omega_engine_governance.domain.council_deliberation.session_directory import (
    SessionPage,
    SessionSummary,
    session_page_from_lookahead,
    validate_session_page_request,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


@dataclass(slots=True)
class InMemorySessionStore:
    _sessions: dict[str, DeliberationSession] = field(default_factory=dict)
    _lock: LockType = field(default_factory=Lock, init=False, repr=False, compare=False)

    def save(self, session: DeliberationSession) -> int:
        stored, expected_revision = self._prepare(session)
        with self._lock:
            self._check_revision(session.id.value, expected_revision)
            self._sessions[session.id.value] = stored
        return stored.storage_revision

    @staticmethod
    def _prepare(session: DeliberationSession) -> tuple[DeliberationSession, int]:
        revision = session.next_storage_revision()
        session.validate_resumption()
        session.validate_appeal()
        session.validate_action_follow_up()
        session.validate_fixture_observations(target_revision=revision)
        session.validate_action_proposals(target_revision=revision)
        session.validate_action_owner_responses(target_revision=revision)
        session.validate_action_attempts(target_revision=revision)
        session.validate_action_reviews(target_revision=revision)
        session.validate_council_statements(target_revision=revision)
        stored = deepcopy(session)
        stored.storage_revision = revision
        return stored, revision - 1

    def _check_revision(self, session_id: str, expected_revision: int) -> None:
        current = self._sessions.get(session_id)
        expected = validate_storage_revision(current.storage_revision, stored=True) if current else 0
        if expected_revision != expected:
            raise DomainInvariantError("SESSION_REVISION_CONFLICT")

    def save_follow_up(self, source: DeliberationSession, child: DeliberationSession) -> tuple[int, int]:
        validate_follow_up_pair(source, child)
        stored_source, source_expected = self._prepare(source)
        stored_child, child_expected = self._prepare(child)
        with self._lock:
            self._check_revision(source.id.value, source_expected)
            self._check_revision(child.id.value, child_expected)
            self._sessions[source.id.value] = stored_source
            self._sessions[child.id.value] = stored_child
        return stored_source.storage_revision, stored_child.storage_revision

    def get(self, session_id: str) -> DeliberationSession | None:
        with self._lock:
            session = self._sessions.get(session_id)
            if session is not None:
                validate_storage_revision(session.storage_revision, stored=True)
                self._validate_stored_appeal(session)
                try:
                    session.validate_resumption()
                except DomainInvariantError as exc:
                    raise DomainInvariantError("INVALID_STORED_RESUMPTION_LINK") from exc
                try:
                    session.validate_action_follow_up()
                except (ValueError, TypeError, AttributeError) as exc:
                    raise DomainInvariantError("INVALID_STORED_ACTION_FOLLOW_UP") from exc
                try:
                    session.validate_fixture_observations()
                except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
                    raise DomainInvariantError("INVALID_STORED_FIXTURE_OBSERVATIONS") from exc
                try:
                    session.validate_action_proposals()
                except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
                    raise DomainInvariantError("INVALID_STORED_ACTION_PROPOSALS") from exc
                try:
                    session.validate_action_owner_responses()
                except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
                    raise DomainInvariantError("INVALID_STORED_ACTION_OWNER_RESPONSES") from exc
                try:
                    session.validate_action_attempts()
                except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
                    raise DomainInvariantError("INVALID_STORED_ACTION_ATTEMPTS") from exc
                try:
                    session.validate_action_reviews()
                except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
                    raise DomainInvariantError("INVALID_STORED_ACTION_REVIEWS") from exc
                try:
                    session.validate_council_statements()
                except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
                    raise DomainInvariantError("INVALID_STORED_COUNCIL_STATEMENTS") from exc
            return deepcopy(session)

    @staticmethod
    def _validate_stored_appeal(session: DeliberationSession) -> None:
        try:
            session.validate_appeal()
        except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
            raise DomainInvariantError("INVALID_STORED_APPEAL") from exc

    def list_page(self, *, limit: int = 20, after_session_id: str | None = None) -> SessionPage:
        validate_session_page_request(limit, after_session_id)
        with self._lock:
            try:
                keys = sorted(key for key in self._sessions
                              if after_session_id is None or key > after_session_id)
                summaries = tuple(self._summary(key) for key in keys[:limit + 1])
            except (ValueError, TypeError, AttributeError) as exc:
                raise DomainInvariantError("INVALID_STORED_SESSION_SUMMARY") from exc
        return session_page_from_lookahead(summaries, limit)

    def _summary(self, key: str) -> SessionSummary:
        session = self._sessions[key]
        if session.id.value != key:
            raise DomainInvariantError("INVALID_STORED_SESSION_SUMMARY")
        return SessionSummary(key, session.council_name, session.topic, session.storage_revision)
