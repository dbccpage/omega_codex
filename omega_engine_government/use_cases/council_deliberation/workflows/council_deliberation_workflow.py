"""Authenticated, proposal-only council decisions. AuthorityEffect: None."""

from __future__ import annotations

import uuid
from contextlib import ExitStack
from copy import deepcopy

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_incident import (
    QueuedHaltIncident,
)
from omega_engine_governance.domain.blackrod_enforcement.queued_halt_ports import ITaskReadback
from omega_engine_governance.domain.blackrod_enforcement.task_observation import TaskObservation
from omega_engine_governance.domain.council_deliberation.action_attempt import (
    ActionAttemptCommand,
    IActionAttemptIncidentReader,
    check_action_attempt,
)
from omega_engine_governance.domain.council_deliberation.action_follow_up import (
    follow_up_link_for_review,
)
from omega_engine_governance.domain.council_deliberation.action_owner_response import (
    SignedActionOwnerResponse,
    check_action_owner_response,
)
from omega_engine_governance.domain.council_deliberation.action_proposal import (
    ActionProposalCommand,
)
from omega_engine_governance.domain.council_deliberation.action_review import (
    ActionReviewCommand,
    CouncilReviewSnapshot,
    check_action_review,
)
from omega_engine_governance.domain.council_deliberation.appeal_source import AppealSourceSnapshot
from omega_engine_governance.domain.council_deliberation.attendance_report import AttendanceCommand
from omega_engine_governance.domain.council_deliberation.council_appeal import (
    CouncilAppealCommand,
    CouncilAppealLink,
)
from omega_engine_governance.domain.council_deliberation.council_profile import CouncilProfile
from omega_engine_governance.domain.council_deliberation.council_statement import (
    SignedCouncilStatement,
    check_council_statement,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    DecisionContext,
    SignedBallot,
    require_identifier,
)
from omega_engine_governance.domain.council_deliberation.decision_defenses import (
    SUPPORTED,
    DefensePolicy,
    EvidenceBasis,
    IDecisionDefender,
)
from omega_engine_governance.domain.council_deliberation.decision_verification import (
    verify_bound_council_decision,
)
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.finalization_request import (
    FinalizationRequest,
    NoQuorumFinalizationRequest,
    RejectionFinalizationRequest,
)
from omega_engine_governance.domain.council_deliberation.fixture_observation import (
    FixtureObservationCommand,
    FixtureObservationInput,
    FixtureObservationResult,
    IFixtureObservationRunner,
    build_fixture_input,
    find_fixture_replay,
    make_fixture_record,
)
from omega_engine_governance.domain.council_deliberation.observation_command import (
    ObservationCommand,
)
from omega_engine_governance.domain.council_deliberation.ports import (
    IActionOwnerResponseAuthenticator,
    ICouncilStatementAuthenticator,
    ISessionStore,
    IVoteAuthenticator,
)
from omega_engine_governance.domain.council_deliberation.resolution_decree import ResolutionDecree
from omega_engine_governance.domain.council_deliberation.resumption_link import ResumptionLink
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.ports import IGovernanceUnitOfWork
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import (
    SequenceNumber,
)
from omega_engine_operations.domain.rop.result import Err, Ok

FIXTURE_RUN_FAILURE_CODES = frozenset({
    "FIXTURE_RUNNER_UNAVAILABLE", "FIXTURE_HOST_MISMATCH", "FIXTURE_OUTPUT_UNAVAILABLE",
    "FIXTURE_EVIDENCE_INVALID", "FIXTURE_BOUT_REFUSED", "FIXTURE_RUN_FAILED",
})


class CouncilDeliberationWorkflow:
    """Existing application boundary; host configuration supplies trust, never the vote request."""

    def __init__(
        self,
        store: ISessionStore,
        uow: IGovernanceUnitOfWork,
        blackrod: BlackrodActiveInterceptor | None = None,
        *,
        authenticator: IVoteAuthenticator | None = None,
        fixture_runner: IFixtureObservationRunner | None = None,
        owner_response_authenticator: IActionOwnerResponseAuthenticator | None = None,
        action_attempt_reader: IActionAttemptIncidentReader | None = None,
        action_attempt_readback: ITaskReadback | None = None,
        statement_authenticator: ICouncilStatementAuthenticator | None = None,
        decision_defender: IDecisionDefender | None = None,
    ) -> None:
        self._store = store
        self._uow = uow
        self._blackrod = blackrod or BlackrodActiveInterceptor()
        self._authenticator = authenticator
        self._fixture_runner = fixture_runner
        self._owner_response_authenticator = owner_response_authenticator
        self._action_attempt_reader = action_attempt_reader
        self._action_attempt_readback = action_attempt_readback
        self._statement_authenticator = statement_authenticator
        self._decision_defender = decision_defender

    def convene_session(
        self,
        council_name: str,
        topic: str,
        session_id: str | None = None,
        *,
        context: DecisionContext | None = None,
        motion_text: str | None = None,
    ) -> DeliberationSession:
        """Freeze configured policy before votes. Context-free sessions remain advisory."""
        sid = session_id if session_id is not None else f"session-{uuid.uuid4().hex[:12]}"
        require_identifier(sid)
        if context is not None and (
            type(context) is not DecisionContext or context.council_id != council_name
        ):
            raise DomainInvariantError("COUNCIL_CONTEXT_MISMATCH")
        with self._uow:
            if self._store.get(sid) is not None:
                raise DomainInvariantError("SESSION_ALREADY_EXISTS")
            session = DeliberationSession(
                id=Identifier(sid),
                version=SequenceNumber(1),
                council_name=council_name,
                topic=topic,
                decision=CouncilDecision(context) if context is not None else None,
                motion_text=motion_text,
            )
            session.validate_motion()
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session

    def appeal_decision(self, source_session_id: str, command: CouncilAppealCommand, *,
                        profiles: tuple[CouncilProfile, ...]) -> DeliberationSession:
        """Start a separately voted appeal while preserving its terminal source."""
        require_identifier(source_session_id)
        if type(command) is not CouncilAppealCommand:
            raise DomainInvariantError("INVALID_APPEAL_COMMAND")
        command.__post_init__()
        with self._uow:
            child = self._store.get(command.child_session_id)
            if child is not None:
                self._validate_appeal_replay(child, source_session_id, command)
                return child
            source = self._appeal_source(source_session_id, command)
            profile = self._appeal_profile(profiles, command)
            link, context = CouncilAppealLink.for_command(command, source, profile)
            child = DeliberationSession(id=Identifier(command.child_session_id), version=SequenceNumber(1),
                council_name=context.council_id, topic=command.topic, decision=CouncilDecision(context),
                motion_text=link.motion_text, appeal_link=link)
            child.validate_appeal()
            storage_revision = self._store.save(child)
        child.storage_revision = storage_revision
        return child

    def _appeal_source(self, source_session_id: str, command: CouncilAppealCommand) -> AppealSourceSnapshot:
        source = self._store.get(source_session_id)
        if source is None:
            raise DomainInvariantError("SESSION_NOT_FOUND")
        if source.id.value != source_session_id:
            raise DomainInvariantError("APPEAL_SOURCE_MISMATCH")
        if source.storage_revision != command.expected_source_revision:
            raise DomainInvariantError("SESSION_REVISION_CONFLICT")
        if (source.status not in (SessionStatus.RESOLVED, SessionStatus.REJECTED) or source.finalization_request is None
                or source.decision is None or source.decision.context.jurisdiction is None):
            raise DomainInvariantError("APPEAL_SOURCE_REQUIRED")
        snapshot = AppealSourceSnapshot.from_session(source)
        if (snapshot.decision.context.digest != command.source_context_digest
                or snapshot.receipt_digest != command.source_receipt_digest):
            raise DomainInvariantError("APPEAL_SOURCE_MISMATCH")
        return snapshot

    @staticmethod
    def _appeal_profile(profiles: tuple[CouncilProfile, ...], command: CouncilAppealCommand) -> CouncilProfile:
        if (type(profiles) is not tuple or any(type(profile) is not CouncilProfile for profile in profiles)
                or len({profile.profile_id for profile in profiles}) != len(profiles)):
            raise DomainInvariantError("INVALID_APPEAL_PROFILES")
        profile = next((profile for profile in profiles if profile.profile_id == command.profile_id), None)
        if profile is None:
            raise DomainInvariantError("COUNCIL_PROFILE_NOT_FOUND")
        if profile.digest != command.profile_digest:
            raise DomainInvariantError("COUNCIL_PROFILE_CHANGED")
        return profile

    @staticmethod
    def _validate_appeal_replay(child: DeliberationSession, source_session_id: str, command: CouncilAppealCommand) -> None:
        child.validate_appeal()
        child.validate_finalization_request()
        if child.appeal_link is None:
            raise DomainInvariantError("SESSION_ALREADY_EXISTS")
        if (child.id.value != command.child_session_id or child.appeal_link.source.session_id != source_session_id
                or child.appeal_link.command != command
                or child.appeal_link.command_digest != command.digest(source_session_id)):
            raise DomainInvariantError("APPEAL_REQUEST_CONFLICT")

    def resume_unfinished_motion(
        self, source_session_id: str, *, child_session_id: str,
        source_context_digest: Digest, source_receipt_digest: Digest,
        profile_id: str, profile_digest: Digest, request_id: str, profiles: tuple[CouncilProfile, ...],
    ) -> DeliberationSession:
        """Create an independent child branch; never reopen or rewrite its closed source."""
        for identifier in (source_session_id, child_session_id, profile_id, request_id):
            require_identifier(identifier)
        if source_session_id == child_session_id:
            raise DomainInvariantError("RESUMPTION_SELF_REFERENCE")
        with self._uow:
            child = self._store.get(child_session_id)
            if child is not None:
                if child.id.value != child_session_id:
                    raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
                self._validate_resumption_replay(
                    child, source_session_id=source_session_id, source_context_digest=source_context_digest,
                    source_receipt_digest=source_receipt_digest, profile_id=profile_id,
                    profile_digest=profile_digest, request_id=request_id,
                )
                return child
            source = self._resumption_source(source_session_id, source_context_digest, source_receipt_digest)
            profile = self._resumption_profile(profiles, profile_id, profile_digest, source.decision.context)
            old_context = source.decision.context
            context = profile.context_for(old_context.motion_id, old_context.motion_revision + 1,
                                          source.motion_text, old_context.evidence_digest)
            link = ResumptionLink.bound_to(
                source_session_id=source_session_id, child_session_id=child_session_id,
                source_context_digest=source_context_digest, source_receipt_digest=source_receipt_digest,
                profile_id=profile_id, profile_digest=profile_digest,
                child_context_digest=context.digest, request_id=request_id,
            )
            child = DeliberationSession(
                id=Identifier(child_session_id), version=SequenceNumber(1), council_name=profile.council_id,
                topic=source.topic, decision=CouncilDecision(context), motion_text=source.motion_text,
                resumption_link=link,
            )
            child.validate_resumption()
            storage_revision = self._store.save(child)
        child.storage_revision = storage_revision
        return child

    @staticmethod
    def _validate_resumption_replay(
        child: DeliberationSession, *, source_session_id: str, source_context_digest: Digest,
        source_receipt_digest: Digest, profile_id: str, profile_digest: Digest, request_id: str,
    ) -> None:
        child.validate_resumption()
        child.validate_finalization_request()
        if child.resumption_link is None:
            raise DomainInvariantError("SESSION_ALREADY_EXISTS")
        try:
            incoming = ResumptionLink.bound_to(
                source_session_id=source_session_id, child_session_id=child.id.value,
                source_context_digest=source_context_digest, source_receipt_digest=source_receipt_digest,
                profile_id=profile_id, profile_digest=profile_digest,
                child_context_digest=child.decision.context.digest, request_id=request_id,
            )
        except DomainInvariantError as exc:
            raise DomainInvariantError("RESUMPTION_REQUEST_CONFLICT") from exc
        if incoming != child.resumption_link:
            raise DomainInvariantError("RESUMPTION_REQUEST_CONFLICT")

    def _resumption_source(
        self, source_session_id: str, context_digest: Digest, receipt_digest: Digest,
    ) -> DeliberationSession:
        source = self._store.get(source_session_id)
        if source is None:
            raise DomainInvariantError("SESSION_NOT_FOUND")
        if source.id.value != source_session_id:
            raise DomainInvariantError("RESUMPTION_SOURCE_MISMATCH")
        source.validate_finalization_request()
        if source.status != SessionStatus.CLOSED_NO_QUORUM:
            raise DomainInvariantError("NO_QUORUM_CLOSURE_REQUIRED")
        if source.appeal_link is not None:
            raise DomainInvariantError("APPEAL_RESUMPTION_UNAVAILABLE")
        decision = self._decision(source)
        if (type(context_digest) is not Digest or context_digest != decision.context.digest
                or type(receipt_digest) is not Digest
                or receipt_digest != source.finalization_request.decision_receipt_digest):
            raise DomainInvariantError("RESUMPTION_SOURCE_MISMATCH")
        if source.motion_text is None:
            raise DomainInvariantError("SOURCE_MOTION_UNAVAILABLE")
        source.validate_motion()
        return source

    @staticmethod
    def _resumption_profile(
        profiles: tuple[CouncilProfile, ...], profile_id: str, profile_digest: Digest, source: DecisionContext,
    ) -> CouncilProfile:
        if (type(profiles) is not tuple or any(type(profile) is not CouncilProfile for profile in profiles)
                or len({profile.profile_id for profile in profiles}) != len(profiles)):
            raise DomainInvariantError("INVALID_RESUMPTION_PROFILES")
        profile = next((profile for profile in profiles if profile.profile_id == profile_id), None)
        if profile is None:
            raise DomainInvariantError("COUNCIL_PROFILE_NOT_FOUND")
        if type(profile_digest) is not Digest or profile.digest != profile_digest:
            raise DomainInvariantError("COUNCIL_PROFILE_CHANGED")
        if (profile.council_id, profile.contract_digest, profile.policy_id, profile.jurisdiction) != (
            source.council_id, source.contract_digest, source.policy_id, source.jurisdiction,
        ):
            raise DomainInvariantError("RESUMPTION_PROFILE_MISMATCH")
        return profile

    def _active_session(self, session_id: str) -> DeliberationSession:
        session = self._store.get(session_id)
        if session is None:
            raise DomainInvariantError("SESSION_NOT_FOUND", f"Session {session_id} not found")
        if session.status in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                              SessionStatus.CLOSED_NO_QUORUM):
            raise DomainInvariantError("SESSION_CLOSED")
        return deepcopy(session)

    @staticmethod
    def _decision(session: DeliberationSession) -> CouncilDecision:
        session.validate_appeal()
        if session.decision is None:
            raise DomainInvariantError(
                "DECISION_CONTEXT_REQUIRED", "Historical sessions are advisory"
            )
        if session.decision.context.council_id != session.council_name or any(
            b.session_id != session.id.value for b in session.decision.ballots
        ):
            raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
        return session.decision

    def record_votes(self, session_id: str, votes: tuple[SignedBallot, ...]) -> DeliberationSession:
        """Authenticate and validate the entire batch before committing any accepted ballot."""
        if type(votes) is not tuple or not votes or any(type(v) is not SignedBallot for v in votes):
            raise DomainInvariantError("AUTHENTICATED_BALLOT_REQUIRED")
        if self._authenticator is None:
            raise DomainInvariantError("VOTE_AUTHENTICATOR_REQUIRED")
        with self._uow:
            session = self._active_session(session_id)
            decision = self._decision(session)
            candidate = decision.with_ballots(votes)
            for ballot in votes:
                if ballot.session_id != session_id:
                    raise DomainInvariantError("BALLOT_SESSION_MISMATCH")
                self._authenticator.verify(ballot)
            session.decision = candidate
            session.validate_appeal()
            session.status = SessionStatus.DELIBERATING
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session

    def ratify_decree(
        self, session_id: str, decree_text: str, passed: bool = True, *,
        request_id: str | None = None,
        defense: tuple[EvidenceBasis, DefensePolicy] | None = None,
    ) -> DeliberationSession:
        """Derive proposal support. Legacy passed=False may refuse, but True cannot confer approval.

        ``defense`` is the optional evidence basis and declared floor of the decision defenses
        (``decision_defenses``), evaluated by the injected ``decision_defender``. When given, a
        decision below the redundancy floor, with an uncited support or with a false target is
        refused by name before any decree is made; without a defender it is refused as
        ``DECISION_DEFENDER_REQUIRED``.
        """
        if type(passed) is not bool or not passed:
            raise DomainInvariantError("DECREE_NOT_PASSED")
        if defense is not None and self._decision_defender is None:
            raise DomainInvariantError("DECISION_DEFENDER_REQUIRED")
        require_identifier(session_id)
        if request_id is not None:
            require_identifier(request_id)
        with self._uow:
            session = self._store.get(session_id)
            if session is None:
                raise DomainInvariantError("SESSION_NOT_FOUND")
            if session.id.value != session_id:
                raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
            session = deepcopy(session)
            if self._replay_finalization(session, decree_text, request_id):
                return session
            decision = self._decision(session)
            decision = verify_bound_council_decision(
                decision, session_id=session_id, expected_context_digest=decision.context.digest,
                motion_text=decree_text, authenticator=self._authenticator,
                appeal_link=session.appeal_link,
            )
            if decision.outcome != "SUPPORTED_PROPOSAL":
                raise DomainInvariantError("DECREE_NOT_PASSED", decision.outcome)
            if defense is not None:
                defended = self._decision_defender.defend(decision, defense[0], defense[1])
                if defended.status != SUPPORTED:
                    raise DomainInvariantError(
                        defended.reasons[0].code, defended.reasons[0].detail
                    )
            decision.context.require_decision_scope()
            audit = self._blackrod.audit_session_for_ratification(session, decree_text)
            if audit.approved:
                decree = ResolutionDecree(
                    session.council_name, decree_text, decision.receipt_digest(session_id)
                )
                session.ratify_resolution(decree)
            else:
                session.apply_blackrod_veto(audit.veto_reason or "BLACKROD_VETO")
            if request_id is not None:
                session.finalization_request = FinalizationRequest.for_command(
                    request_id, session_id, decision.context, decree_text,
                )
                session.validate_finalization_request()
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        if not audit.approved:
            raise DomainInvariantError(
                "BLACKROD_VETO", audit.veto_reason or "Blackrod vetoed ratification"
            )
        return session

    def _replay_finalization(self, session: DeliberationSession, text: str, request_id: str | None) -> bool:
        session.validate_finalization_request()
        if session.status not in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                                  SessionStatus.CLOSED_NO_QUORUM):
            return False
        record = session.finalization_request
        if type(record) is not FinalizationRequest or request_id is None or record.request_id != request_id:
            raise DomainInvariantError("SESSION_CLOSED")
        decision = self._decision(session)
        try:
            incoming = FinalizationRequest.for_command(
                request_id, session.id.value, decision.context, text,
            )
        except DomainInvariantError as exc:
            raise DomainInvariantError("FINALIZATION_REQUEST_CONFLICT") from exc
        if incoming != record:
            raise DomainInvariantError("FINALIZATION_REQUEST_CONFLICT")
        if session.status is SessionStatus.VETOED:
            raise DomainInvariantError("BLACKROD_VETO", session.blackrod_veto_reason)
        return True

    def close_rejected_proposal(
        self, session_id: str, context_digest: Digest, motion_text: str, *, request_id: str,
    ) -> DeliberationSession:
        """Close a currently authenticated rejected vote, without issuing a decree or veto."""
        require_identifier(session_id)
        require_identifier(request_id)
        with self._uow:
            session = self._store.get(session_id)
            if session is None:
                raise DomainInvariantError("SESSION_NOT_FOUND")
            if session.id.value != session_id:
                raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
            session = deepcopy(session)
            if self._replay_rejection(session, context_digest, motion_text, request_id):
                return session
            decision = verify_bound_council_decision(
                self._decision(session), session_id=session_id, expected_context_digest=context_digest,
                motion_text=motion_text, authenticator=self._authenticator,
                appeal_link=session.appeal_link,
            )
            if decision.outcome != "REJECTED":
                raise DomainInvariantError("REJECTED_PROPOSAL_REQUIRED", decision.outcome)
            session.decision = decision
            record = RejectionFinalizationRequest.for_command(
                request_id, session_id, context_digest, motion_text, decision.receipt_digest(session_id),
            )
            session.close_rejected_proposal(record)
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session

    def _replay_rejection(
        self, session: DeliberationSession, context_digest: Digest, motion_text: str, request_id: str,
    ) -> bool:
        session.validate_finalization_request()
        if session.status not in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                                  SessionStatus.CLOSED_NO_QUORUM):
            return False
        record = session.finalization_request
        if (session.status != SessionStatus.REJECTED or type(record) is not RejectionFinalizationRequest
                or record.request_id != request_id):
            raise DomainInvariantError("SESSION_CLOSED")
        try:
            incoming = RejectionFinalizationRequest.for_command(
                request_id, session.id.value, context_digest, motion_text, record.decision_receipt_digest,
            )
        except DomainInvariantError as exc:
            raise DomainInvariantError("FINALIZATION_REQUEST_CONFLICT") from exc
        if incoming != record:
            raise DomainInvariantError("FINALIZATION_REQUEST_CONFLICT")
        return True

    def close_without_quorum(
        self, session_id: str, context_digest: Digest, motion_text: str, *, request_id: str,
    ) -> DeliberationSession:
        """Close an authenticated no-quorum proposal; its motion remains unfinished."""
        require_identifier(session_id)
        require_identifier(request_id)
        with self._uow:
            session = self._store.get(session_id)
            if session is None:
                raise DomainInvariantError("SESSION_NOT_FOUND")
            if session.id.value != session_id:
                raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
            session = deepcopy(session)
            if self._replay_no_quorum_close(session, context_digest, motion_text, request_id):
                return session
            decision = verify_bound_council_decision(
                self._decision(session), session_id=session_id, expected_context_digest=context_digest,
                motion_text=motion_text, authenticator=self._authenticator,
                appeal_link=session.appeal_link,
            )
            if decision.outcome != "NO_QUORUM":
                raise DomainInvariantError("NO_QUORUM_REQUIRED", decision.outcome)
            session.decision = decision
            record = NoQuorumFinalizationRequest.for_command(
                request_id, session_id, context_digest, motion_text, decision.receipt_digest(session_id),
            )
            session.close_without_quorum(record)
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session

    def _replay_no_quorum_close(
        self, session: DeliberationSession, context_digest: Digest, motion_text: str, request_id: str,
    ) -> bool:
        session.validate_finalization_request()
        if session.status not in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                                  SessionStatus.CLOSED_NO_QUORUM):
            return False
        record = session.finalization_request
        if (session.status != SessionStatus.CLOSED_NO_QUORUM or type(record) is not NoQuorumFinalizationRequest
                or record.request_id != request_id):
            raise DomainInvariantError("SESSION_CLOSED")
        try:
            incoming = NoQuorumFinalizationRequest.for_command(
                request_id, session.id.value, context_digest, motion_text, record.decision_receipt_digest,
            )
        except DomainInvariantError as exc:
            raise DomainInvariantError("FINALIZATION_REQUEST_CONFLICT") from exc
        if incoming != record:
            raise DomainInvariantError("FINALIZATION_REQUEST_CONFLICT")
        return True

    def verify_recorded_proposal(self, session_id: str, expected_context_digest: Digest) -> Digest:
        """Read-only current-grant verification of an already finalized, context-pinned proposal."""
        require_identifier(session_id)
        session = self._store.get(session_id)
        if session is None:
            raise DomainInvariantError("SESSION_NOT_FOUND")
        if session.id.value != session_id:
            raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
        decision = self._decision(session)
        if session.status is not SessionStatus.RESOLVED or session.decree is None:
            raise DomainInvariantError("FINALIZED_PROPOSAL_REQUIRED")
        decree = session.decree
        decision = verify_bound_council_decision(
            decision, session_id=session_id, expected_context_digest=expected_context_digest,
            motion_text=decree.decree_text, authenticator=self._authenticator,
            appeal_link=session.appeal_link,
        )
        decision.validate_decree(session_id, decree.council_name, decree.decree_text,
                                 decree.evidence_digest)
        return decision.receipt_digest(session_id)

    def record_observation(
        self, session_id: str, context_digest: Digest, kind: str, text: str,
        detail: str | None = None, *, request_id: str | None = None,
    ) -> DeliberationSession:
        """Record supplied text, without authenticating the attributed speaker or participation."""
        with self._uow:
            session = self._store.get(session_id)
            if session is None:
                raise DomainInvariantError("SESSION_NOT_FOUND")
            session = deepcopy(session)
            session.validate_finalization_request()
            decision = self._decision(session)
            if type(context_digest) is not Digest or context_digest != decision.context.digest:
                raise DomainInvariantError("OBSERVATION_CONTEXT_MISMATCH")
            command = ObservationCommand(kind, text, detail)
            command_digest = command.digest(session_id, context_digest)
            if request_id is not None:
                require_identifier(request_id)
                previous = session.observation_requests.get(request_id)
                if previous is not None:
                    if previous != command_digest:
                        raise DomainInvariantError("OBSERVATION_REQUEST_CONFLICT")
                    return session
            if session.status in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                                  SessionStatus.CLOSED_NO_QUORUM):
                raise DomainInvariantError("SESSION_CLOSED")
            session.append_observation(command, request_id)
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session

    def run_fixture_observation(
        self, session_id: str, command: FixtureObservationCommand,
    ) -> DeliberationSession:
        """Retain scripted fixture artifacts only against the unchanged captured session."""
        require_identifier(session_id)
        with self._uow:
            session = self._fixture_session(session_id)
            if find_fixture_replay(session, command) is not None:
                return session
            captured = self._capture_fixture_input(session, command)

        result = self._run_fixture(captured)

        with self._uow:
            session = self._fixture_session(session_id)
            if find_fixture_replay(session, command) is not None:
                return session
            current = self._capture_fixture_input(session, command)
            if current != captured:
                raise DomainInvariantError("FIXTURE_INPUT_CHANGED")
            record = make_fixture_record(captured, result, len(session.fixture_observations) + 1)
            session.fixture_observations += (record,)
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session

    def _fixture_session(self, session_id: str) -> DeliberationSession:
        session = self._store.get(session_id)
        if session is None:
            raise DomainInvariantError("SESSION_NOT_FOUND")
        if session.id.value != session_id:
            raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
        session = deepcopy(session)
        session.validate_finalization_request()
        return session

    @staticmethod
    def _capture_fixture_input(
        session: DeliberationSession, command: FixtureObservationCommand,
    ) -> FixtureObservationInput:
        if type(session.status) is not SessionStatus or session.status not in (
            SessionStatus.CONVENED, SessionStatus.DELIBERATING,
        ):
            raise DomainInvariantError("SESSION_CLOSED")
        if session.storage_revision != command.expected_storage_revision:
            raise DomainInvariantError("SESSION_REVISION_CONFLICT")
        session.next_storage_revision()
        return build_fixture_input(session, command)

    def _run_fixture(self, captured: FixtureObservationInput) -> FixtureObservationResult:
        if self._fixture_runner is None:
            raise DomainInvariantError("FIXTURE_RUNNER_UNAVAILABLE")
        try:
            result = self._fixture_runner.run(captured)
        except Exception as exc:
            raise DomainInvariantError("FIXTURE_RUN_FAILED") from exc
        if isinstance(result, Err):
            code = getattr(result.error, "code", None)
            safe_code = code if type(code) is str and code in FIXTURE_RUN_FAILURE_CODES else "FIXTURE_RUN_FAILED"
            raise DomainInvariantError(safe_code)
        if not isinstance(result, Ok) or type(result.value) is not FixtureObservationResult:
            raise DomainInvariantError("FIXTURE_RUN_FAILED")
        return result.value

    def veto_session(self, session_id: str, reason: str) -> DeliberationSession:
        with self._uow:
            session = self._active_session(session_id)
            session.apply_blackrod_veto(reason)
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session

    def record_action_review(
        self, session_id: str, context_digest: Digest, command: ActionReviewCommand, *,
        request_id: str, expected_storage_revision: int, profiles: tuple[CouncilProfile, ...] = (),
    ) -> DeliberationSession:
        """Retain a separately resolved council review without changing either decision."""
        require_identifier(session_id)
        identity = {"request_id": request_id, "expected_storage_revision": expected_storage_revision,
                    "context_digest": context_digest}
        child = None
        with self._uow:
            session = self._fixture_session(session_id)
            if not check_action_review(session, command, **identity):
                self._validate_follow_up_replay(session, request_id)
                return session
            review = self._store.get(command.review_session_id)
            if review is None:
                raise DomainInvariantError("ACTION_REVIEW_SESSION_NOT_FOUND")
            if review.id.value != command.review_session_id:
                raise DomainInvariantError("ACTION_REVIEW_SNAPSHOT_MISMATCH")
            snapshot = CouncilReviewSnapshot.from_session(review)
            if command.follow_up is not None:
                child = self._prepare_action_follow_up(session, command, profiles)
            session.record_action_review(command, review_snapshot=snapshot,
                child_context=child.decision.context if child else None, **identity)
            if child is not None:
                child.action_follow_up_link = follow_up_link_for_review(session, session.action_reviews[-1])
                child.validate_action_follow_up()
                storage_revision, child_revision = self._store.save_follow_up(session, child)
            else:
                storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        if child is not None:
            child.storage_revision = child_revision
        return session

    def _prepare_action_follow_up(self, source, command, profiles) -> DeliberationSession:
        spec = command.follow_up
        if (type(profiles) is not tuple or any(type(profile) is not CouncilProfile for profile in profiles)
                or len({profile.profile_id for profile in profiles}) != len(profiles)):
            raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_PROFILES")
        profile = next((profile for profile in profiles if profile.profile_id == spec.profile_id), None)
        if profile is None:
            raise DomainInvariantError("COUNCIL_PROFILE_NOT_FOUND")
        context = spec.context_for(profile)
        if (context.council_id, context.contract_digest, context.policy_id, context.jurisdiction) != (
            source.decision.context.council_id, source.decision.context.contract_digest, source.decision.context.policy_id,
            source.decision.context.jurisdiction,
        ):
            raise DomainInvariantError("ACTION_FOLLOW_UP_CONTEXT_MISMATCH")
        if self._store.get(spec.child_session_id) is not None:
            raise DomainInvariantError("SESSION_ALREADY_EXISTS")
        return DeliberationSession(id=Identifier(spec.child_session_id), version=SequenceNumber(1),
            council_name=context.council_id, topic=spec.topic, decision=CouncilDecision(context), motion_text=spec.motion_text)

    def _validate_follow_up_replay(self, source, request_id: str) -> None:
        record = next(record for record in source.action_reviews if record.request_id == request_id)
        if record.command.follow_up is None:
            return
        spec = record.command.follow_up
        child = self._store.get(spec.child_session_id)
        if child is None:
            raise DomainInvariantError("ACTION_FOLLOW_UP_CHILD_UNAVAILABLE")
        child.validate_action_follow_up()
        child.validate_finalization_request()
        if (child.id.value != spec.child_session_id or child.action_follow_up_link != follow_up_link_for_review(source, record)
                or child.decision.context != record.child_context):
            raise DomainInvariantError("ACTION_FOLLOW_UP_CHILD_MISMATCH")

    def record_action_attempt(
        self, session_id: str, context_digest: Digest, command: ActionAttemptCommand, *,
        request_id: str, expected_storage_revision: int,
    ) -> DeliberationSession:
        """Capture downstream history and fresh readback without requesting any effect."""
        require_identifier(session_id)
        identity = {"request_id": request_id, "expected_storage_revision": expected_storage_revision,
                    "context_digest": context_digest}
        with self._uow:
            session = self._fixture_session(session_id)
            if not check_action_attempt(session, command, **identity):
                return session
        incident, readback = self._read_action_attempt(command)
        with self._uow:
            session = self._fixture_session(session_id)
            if not check_action_attempt(session, command, **identity):
                return session
            session.record_action_attempt(command, incident=incident, readback=readback, **identity)
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session

    def _read_action_attempt(self, command: ActionAttemptCommand) -> tuple[QueuedHaltIncident, TaskObservation]:
        if self._action_attempt_reader is None or self._action_attempt_readback is None:
            raise DomainInvariantError("ACTION_ATTEMPT_SOURCE_UNAVAILABLE")
        try:
            incident = self._action_attempt_reader.get(command.downstream_request_id)
        except Exception as exc:
            raise DomainInvariantError("ACTION_ATTEMPT_SOURCE_UNAVAILABLE") from exc
        if incident is None:
            raise DomainInvariantError("ACTION_ATTEMPT_INCIDENT_NOT_FOUND")
        if type(incident) is not QueuedHaltIncident:
            raise DomainInvariantError("INVALID_ACTION_ATTEMPT_EVIDENCE")
        incident.__post_init__()
        if (incident.request.request_id, incident.request.canonical_digest, incident.revision) != (
            command.downstream_request_id, command.downstream_request_digest, command.expected_incident_revision,
        ):
            raise DomainInvariantError("ACTION_ATTEMPT_INCIDENT_MISMATCH")
        try:
            readback = self._action_attempt_readback.read(
                incident.request.task_id, expected_version=incident.request.expected_version,
            )
        except Exception as exc:
            raise DomainInvariantError("ACTION_ATTEMPT_READBACK_UNAVAILABLE") from exc
        if type(readback) is not TaskObservation:
            raise DomainInvariantError("INVALID_ACTION_ATTEMPT_EVIDENCE")
        readback.__post_init__()
        return incident, readback

    def record_council_statement(
        self, session_id: str, statement: SignedCouncilStatement,
    ) -> DeliberationSession:
        """Retain attributed speech without changing votes, attendance or decision identity."""
        require_identifier(session_id)
        if type(statement) is not SignedCouncilStatement:
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")
        statement.__post_init__()
        if statement.session_id != session_id:
            raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
        with ExitStack() as authorization:
            with self._uow:
                session = self._fixture_session(session_id)
                if not check_council_statement(session, statement):
                    return session
                if self._statement_authenticator is None:
                    raise DomainInvariantError("STATEMENT_AUTHENTICATOR_UNAVAILABLE")
                authorization.enter_context(self._statement_authenticator.authorize(statement))
                session.record_council_statement(statement)
                storage_revision = self._store.save(session)
            session.storage_revision = storage_revision
        return session

    def record_action_owner_response(
        self, session_id: str, response: SignedActionOwnerResponse,
    ) -> DeliberationSession:
        """Admit one scoped owner response; retain exact replays without renewing authority."""
        require_identifier(session_id)
        if type(response) is not SignedActionOwnerResponse:
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE")
        response.__post_init__()
        if response.session_id != session_id:
            raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
        with ExitStack() as authorization:
            with self._uow:
                session = self._store.get(session_id)
                if session is None:
                    raise DomainInvariantError("SESSION_NOT_FOUND")
                if session.id.value != session_id:
                    raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
                session = deepcopy(session)
                if not check_action_owner_response(session, response):
                    return session
                if self._owner_response_authenticator is None:
                    raise DomainInvariantError("ACTION_OWNER_RESPONSE_AUTHENTICATOR_UNAVAILABLE")
                authorization.enter_context(self._owner_response_authenticator.authorize(response))
                session.record_action_owner_response(response)
                storage_revision = self._store.save(session)
            session.storage_revision = storage_revision
        return session

    def record_action_proposal(
        self, session_id: str, context_digest: Digest, command: ActionProposalCommand, *,
        request_id: str, expected_storage_revision: int, source_receipt_digest: Digest,
    ) -> DeliberationSession:
        """Annotate a historical resolved proposal without admitting consent or execution."""
        require_identifier(session_id)
        require_identifier(request_id)
        with self._uow:
            session = self._store.get(session_id)
            if session is None:
                raise DomainInvariantError("SESSION_NOT_FOUND")
            if session.id.value != session_id:
                raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
            session = deepcopy(session)
            decision = self._decision(session)
            if type(context_digest) is not Digest or context_digest != decision.context.digest:
                raise DomainInvariantError("ACTION_PROPOSAL_CONTEXT_MISMATCH")
            if not session.record_action_proposal(
                command, request_id=request_id, expected_storage_revision=expected_storage_revision,
                source_receipt_digest=source_receipt_digest,
            ):
                return session
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session

    def record_attendance(
        self, session_id: str, context_digest: Digest, command: AttendanceCommand, *, request_id: str,
    ) -> DeliberationSession:
        """Persist an operator report; never infer identity, voting participation or quorum."""
        require_identifier(session_id)
        require_identifier(request_id)
        with self._uow:
            session = self._store.get(session_id)
            if session is None:
                raise DomainInvariantError("SESSION_NOT_FOUND")
            if session.id.value != session_id:
                raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
            session = deepcopy(session)
            session.validate_finalization_request()
            decision = self._decision(session)
            if type(context_digest) is not Digest or context_digest != decision.context.digest:
                raise DomainInvariantError("ATTENDANCE_CONTEXT_MISMATCH")
            if not session.record_attendance(command, request_id):
                return session
            storage_revision = self._store.save(session)
        session.storage_revision = storage_revision
        return session
