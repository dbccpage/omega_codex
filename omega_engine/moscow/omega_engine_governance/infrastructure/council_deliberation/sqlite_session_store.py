"""SQLite Deliberation Session Store.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from datetime import datetime, timezone

from omega_engine_governance.domain.council_deliberation.action_follow_up import (
    validate_follow_up_pair,
)
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
    validate_storage_revision,
)
from omega_engine_governance.domain.council_deliberation.resolution_decree import ResolutionDecree
from omega_engine_governance.domain.council_deliberation.session_directory import (
    SessionPage,
    SessionSummary,
    session_page_from_lookahead,
    validate_session_page_request,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import (
    SequenceNumber,
)
from omega_engine_governance.infrastructure.council_deliberation.action_attempt_codec import (
    decode_action_attempts,
    encode_action_attempts,
)
from omega_engine_governance.infrastructure.council_deliberation.action_follow_up_codec import (
    decode_action_follow_up,
    encode_action_follow_up,
)
from omega_engine_governance.infrastructure.council_deliberation.action_owner_response_codec import (
    decode_action_owner_responses,
    encode_action_owner_responses,
)
from omega_engine_governance.infrastructure.council_deliberation.action_proposal_codec import (
    decode_action_proposals,
    encode_action_proposals,
)
from omega_engine_governance.infrastructure.council_deliberation.action_review_codec import (
    decode_action_reviews,
    encode_action_reviews,
)
from omega_engine_governance.infrastructure.council_deliberation.appeal_codec import (
    decode_appeal,
    encode_appeal,
)
from omega_engine_governance.infrastructure.council_deliberation.attendance_codec import (
    decode_attendance,
    encode_attendance,
)
from omega_engine_governance.infrastructure.council_deliberation.decision_codec import (
    decode_decision,
    encode_decision,
)
from omega_engine_governance.infrastructure.council_deliberation.finalization_codec import (
    decode_finalization,
    encode_finalization,
)
from omega_engine_governance.infrastructure.council_deliberation.fixture_observation_codec import (
    decode_fixture_observations,
    encode_fixture_observations,
)
from omega_engine_governance.infrastructure.council_deliberation.observation_codec import (
    decode_observations,
    encode_observations,
)
from omega_engine_governance.infrastructure.council_deliberation.resumption_codec import (
    decode_resumption,
    encode_resumption,
)
from omega_engine_governance.infrastructure.council_deliberation.statement_codec import (
    decode_statements,
    encode_statements,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)


class SqliteSessionStore:
    """Persists and retrieves DeliberationSession aggregate roots using SQLite."""

    def __init__(self, uow: SqliteGovernanceUnitOfWork) -> None:
        self._uow = uow

    def save(self, session: DeliberationSession) -> int:
        revision = session.next_storage_revision()
        expected_revision = revision - 1
        session.validate_motion()
        now_iso = datetime.now(timezone.utc).isoformat()

        decree_json = (
            json.dumps({
                "council_name": session.decree.council_name,
                "decree_text": session.decree.decree_text,
                "evidence_digest": session.decree.evidence_digest.value if session.decree.evidence_digest else None,
                "decree_id": session.decree.id.value,
            })
            if session.decree is not None
            else None
        )
        values = {
            "session_id": session.id.value, "council_name": session.council_name,
            "topic": session.topic, "status": session.status.value,
            "votes_json": json.dumps(session.votes), "decree_json": decree_json,
            "blackrod_veto_reason": session.blackrod_veto_reason, "version": session.version.value,
            "created_at": now_iso, "updated_at": now_iso,
            "decision_json": encode_decision(session.decision),
            "observations_json": encode_observations(session), "motion_text": session.motion_text,
            "finalization_request_json": encode_finalization(session),
            "attendance_json": encode_attendance(session), "storage_revision": revision,
            "resumption_json": encode_resumption(session),
            "fixture_observations_json": encode_fixture_observations(session),
            "action_proposals_json": encode_action_proposals(session, target_revision=revision),
            "action_owner_responses_json": encode_action_owner_responses(session, target_revision=revision),
            "action_attempts_json": encode_action_attempts(session, target_revision=revision),
            "action_reviews_json": encode_action_reviews(session, target_revision=revision),
            "action_follow_up_json": encode_action_follow_up(session),
            "statements_json": encode_statements(session, target_revision=revision),
            "appeal_json": encode_appeal(session),
            "expected_revision": expected_revision,
        }
        cursor = self._uow.connection.cursor()
        if expected_revision == 0:
            self._insert(cursor, values)
        else:
            self._update(cursor, values)
        if cursor.rowcount != 1:
            raise DomainInvariantError("SESSION_REVISION_CONFLICT")
        self._uow.register_aggregate(session)
        return revision

    def save_follow_up(self, source: DeliberationSession, child: DeliberationSession) -> tuple[int, int]:
        if not self._uow.connection.in_transaction:
            raise DomainInvariantError("FOLLOW_UP_TRANSACTION_REQUIRED")
        validate_follow_up_pair(source, child)
        return self.save(source), self.save(child)

    @staticmethod
    def _insert(cursor, values: dict) -> None:
        cursor.execute("""
            INSERT INTO council_sessions
            (session_id, council_name, topic, status, votes_json, decree_json, blackrod_veto_reason,
             version, created_at, updated_at, decision_json, observations_json, motion_text,
             finalization_request_json, attendance_json, storage_revision, resumption_json,
             fixture_observations_json, action_proposals_json, action_owner_responses_json, action_attempts_json,
             action_reviews_json, action_follow_up_json, statements_json, appeal_json)
            VALUES (:session_id, :council_name, :topic, :status, :votes_json, :decree_json,
                    :blackrod_veto_reason, :version, :created_at, :updated_at, :decision_json,
                    :observations_json, :motion_text, :finalization_request_json, :attendance_json,
                    :storage_revision, :resumption_json, :fixture_observations_json, :action_proposals_json,
                    :action_owner_responses_json, :action_attempts_json, :action_reviews_json, :action_follow_up_json,
                    :statements_json, :appeal_json)
            ON CONFLICT(session_id) DO NOTHING
        """, values)

    @staticmethod
    def _update(cursor, values: dict) -> None:
        cursor.execute("""
            UPDATE council_sessions SET
                council_name = :council_name, topic = :topic, status = :status,
                votes_json = :votes_json, decree_json = :decree_json,
                blackrod_veto_reason = :blackrod_veto_reason, version = :version,
                updated_at = :updated_at, decision_json = :decision_json,
                observations_json = :observations_json, motion_text = :motion_text,
                finalization_request_json = :finalization_request_json,
                attendance_json = :attendance_json, storage_revision = :storage_revision,
                resumption_json = :resumption_json, fixture_observations_json = :fixture_observations_json,
                action_proposals_json = :action_proposals_json, action_owner_responses_json = :action_owner_responses_json,
                action_attempts_json = :action_attempts_json, action_reviews_json = :action_reviews_json,
                action_follow_up_json = :action_follow_up_json, statements_json = :statements_json,
                appeal_json = :appeal_json
            WHERE session_id = :session_id AND storage_revision = :expected_revision
        """, values)

    def list_page(self, *, limit: int = 20, after_session_id: str | None = None) -> SessionPage:
        validate_session_page_request(limit, after_session_id)
        query = "SELECT session_id, council_name, topic, storage_revision FROM council_sessions"
        parameters: tuple = (limit + 1,)
        if after_session_id is not None:
            query += " WHERE session_id COLLATE BINARY > ?"
            parameters = (after_session_id, limit + 1)
        query += " ORDER BY session_id COLLATE BINARY ASC LIMIT ?"
        rows = self._uow.connection.execute(query, parameters).fetchall()
        summaries = tuple(SessionSummary(
            row["session_id"], row["council_name"], row["topic"], row["storage_revision"],
        ) for row in rows)
        return session_page_from_lookahead(summaries, limit)

    def get(self, session_id: str) -> DeliberationSession | None:
        conn = self._uow.connection
        cursor = conn.cursor()
        cursor.execute(
            """
            SELECT session_id, council_name, topic, status, votes_json, decree_json, blackrod_veto_reason, version, decision_json, observations_json, motion_text, finalization_request_json, attendance_json, storage_revision, resumption_json, fixture_observations_json, action_proposals_json, action_owner_responses_json, action_attempts_json, action_reviews_json, action_follow_up_json, statements_json, appeal_json
            FROM council_sessions
            WHERE session_id = ?
            """,
            (session_id,),
        )
        row = cursor.fetchone()
        if not row:
            return None

        revision = validate_storage_revision(row["storage_revision"], stored=True)
        votes = json.loads(row["votes_json"])
        decree = None
        if row["decree_json"]:
            d_dict = json.loads(row["decree_json"])
            ev_dig = Digest(d_dict["evidence_digest"]) if d_dict.get("evidence_digest") else Digest("0"*64)
            decree = ResolutionDecree(
                council_name=d_dict["council_name"],
                decree_text=d_dict["decree_text"],
                evidence_digest=ev_dig,
                decree_id=d_dict.get("decree_id"),
            )

        decision = decode_decision(row["decision_json"], row["session_id"], row["council_name"])
        observations = decode_observations(
            row["observations_json"], row["session_id"],
            decision.context.digest.value if decision else None,
        )
        session = DeliberationSession(
            id=Identifier(row["session_id"]),
            version=SequenceNumber(row["version"]),
            storage_revision=revision,
            resumption_link=decode_resumption(row["resumption_json"]),
            fixture_observations=decode_fixture_observations(
                row["fixture_observations_json"], row["session_id"], decision.context.digest if decision else None,
            ),
            council_name=row["council_name"],
            topic=row["topic"],
            status=SessionStatus(row["status"]),
            votes=votes,
            decision=decision,
            decree=decree,
            blackrod_veto_reason=row["blackrod_veto_reason"],
            motion_text=row["motion_text"],
            finalization_request=decode_finalization(row["finalization_request_json"]),
            attendance_reports=decode_attendance(
                row["attendance_json"], row["session_id"], decision.context if decision else None,
            ),
            **observations,
        )
        self._validate_decision_decree(session)
        try:
            session.validate_finalization_request()
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_STORED_FINALIZATION_REQUEST") from exc
        try:
            session.validate_motion()
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_STORED_MOTION") from exc
        try:
            session.validate_resumption()
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_STORED_RESUMPTION_LINK") from exc
        session.action_follow_up_link = decode_action_follow_up(row["action_follow_up_json"], session)
        session.appeal_link = decode_appeal(row["appeal_json"], session)
        try:
            session.validate_appeal()
        except (ValueError, TypeError, AttributeError) as exc:
            raise DomainInvariantError("INVALID_STORED_APPEAL") from exc
        try:
            session.validate_action_follow_up()
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_STORED_ACTION_FOLLOW_UP") from exc
        session.statements = decode_statements(row["statements_json"], session)
        try:
            session.validate_fixture_observations()
        except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
            raise DomainInvariantError("INVALID_STORED_FIXTURE_OBSERVATIONS") from exc
        session.action_proposals = decode_action_proposals(row["action_proposals_json"], session)
        session.action_owner_responses = decode_action_owner_responses(row["action_owner_responses_json"], session)
        session.action_attempts = decode_action_attempts(row["action_attempts_json"], session)
        session.action_reviews = decode_action_reviews(row["action_reviews_json"], session)
        return session

    @staticmethod
    def _validate_decision_decree(session: DeliberationSession) -> None:
        if session.decision is None:
            return
        if (session.status is SessionStatus.RESOLVED) != (session.decree is not None):
            raise DomainInvariantError("INVALID_STORED_DECREE")
        if session.decree is None:
            return
        decree = session.decree
        decision = session.decision
        try:
            decision.validate_decree(session.id.value, decree.council_name,
                                     decree.decree_text, decree.evidence_digest)
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_STORED_DECREE", str(exc)) from exc
