"""Bounded stored-meeting metadata; not a decision verification. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_governance.domain.council_deliberation.decision import require_identifier
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    validate_storage_revision,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


def validate_session_page_request(limit: int, after_session_id: str | None) -> None:
    if type(limit) is not int or not 1 <= limit <= 50:
        raise DomainInvariantError("INVALID_SESSION_PAGE_REQUEST")
    if after_session_id is not None:
        try:
            require_identifier(after_session_id)
        except (ValueError, TypeError) as exc:
            raise DomainInvariantError("INVALID_SESSION_PAGE_REQUEST") from exc


def _validate_text(value: str, maximum_bytes: int) -> None:
    if type(value) is not str or len(value.encode("utf-8")) > maximum_bytes:
        raise DomainInvariantError("INVALID_STORED_SESSION_SUMMARY")


@dataclass(frozen=True, slots=True)
class SessionSummary:
    session_id: str
    council_name: str
    topic: str
    storage_revision: int

    def __post_init__(self) -> None:
        try:
            require_identifier(self.session_id)
            _validate_text(self.council_name, 1024)
            _validate_text(self.topic, 4096)
            validate_storage_revision(self.storage_revision, stored=True)
        except (ValueError, TypeError) as exc:
            raise DomainInvariantError("INVALID_STORED_SESSION_SUMMARY") from exc

    def to_payload(self) -> dict:
        return {
            "session_id": self.session_id,
            "council_name": self.council_name,
            "topic": self.topic,
            "storage_revision": self.storage_revision,
        }


@dataclass(frozen=True, slots=True)
class SessionPage:
    items: tuple[SessionSummary, ...]
    next_cursor: str | None


def session_page_from_lookahead(items: tuple[SessionSummary, ...], limit: int) -> SessionPage:
    returned = items[:limit]
    next_cursor = returned[-1].session_id if len(items) > limit else None
    return SessionPage(returned, next_cursor)
