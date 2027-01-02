"""Deliberation Session Aggregate Root.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_incident import (
    QueuedHaltIncident,
)
from omega_engine_governance.domain.blackrod_enforcement.task_observation import TaskObservation
from omega_engine_governance.domain.council_deliberation.action_attempt import (
    ActionAttemptCommand,
    ActionAttemptRecord,
    record_action_attempt,
    validate_action_attempts,
)
from omega_engine_governance.domain.council_deliberation.action_follow_up import ActionFollowUpLink
from omega_engine_governance.domain.council_deliberation.action_owner_response import (
    ActionOwnerResponse,
    SignedActionOwnerResponse,
    record_action_owner_response,
    validate_action_owner_responses,
)
from omega_engine_governance.domain.council_deliberation.action_proposal import (
    ActionProposal,
    ActionProposalCommand,
    record_action_proposal,
    validate_action_proposals,
)
from omega_engine_governance.domain.council_deliberation.action_review import (
    ActionReviewCommand,
    ActionReviewRecord,
    CouncilReviewSnapshot,
    record_action_review,
    validate_action_reviews,
)
from omega_engine_governance.domain.council_deliberation.attendance_report import (
    AttendanceCommand,
    AttendanceReport,
    validate_attendance_history,
)
from omega_engine_governance.domain.council_deliberation.council_appeal import CouncilAppealLink
from omega_engine_governance.domain.council_deliberation.council_profile import motion_digest
from omega_engine_governance.domain.council_deliberation.council_statement import (
    CouncilStatement,
    SignedCouncilStatement,
    record_council_statement,
    validate_council_statements,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    DecisionContext,
    require_identifier,
)
from omega_engine_governance.domain.council_deliberation.finalization_request import (
    FinalizationRequest,
    NoQuorumFinalizationRequest,
    RejectionFinalizationRequest,
)
from omega_engine_governance.domain.council_deliberation.fixture_observation import (
    FixtureObservationRecord,
    validate_fixture_history,
)
from omega_engine_governance.domain.council_deliberation.observation_command import (
    OBSERVATION_FIELDS,
    ObservationCommand,
)
from omega_engine_governance.domain.council_deliberation.resumption_link import ResumptionLink
from omega_engine_governance.domain.shared_kernel.entities.aggregate_root import AggregateRoot
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier

from .resolution_decree import ResolutionDecree
from .session_status import SessionStatus

MAX_SESSION_REVISION = (1 << 63) - 1


def validate_storage_revision(value: int, *, stored: bool = False) -> int:
    minimum = 1 if stored else 0
    if type(value) is not int or not minimum <= value <= MAX_SESSION_REVISION:
        code = "INVALID_STORED_SESSION_REVISION" if stored else "INVALID_SESSION_REVISION"
        raise DomainInvariantError(code)
    return value


@dataclass(slots=True, eq=False)
class DeliberationSession(AggregateRoot[Identifier]):
    """Aggregate root tracking a formal council deliberation session and votes."""

    council_name: str = ""
    topic: str = ""
    status: SessionStatus = SessionStatus.CONVENED
    votes: dict[str, bool] = field(default_factory=dict)
    decision: CouncilDecision | None = None
    decree: ResolutionDecree | None = None
    blackrod_veto_reason: str | None = None
    woland_interjections: list[dict[str, str]] = field(default_factory=list)
    yeshua_proclamations: list[str] = field(default_factory=list)
    divine_revelations: list[str] = field(default_factory=list)
    anomalon_postcards: list[dict[str, str]] = field(default_factory=list)
    observation_requests: dict[str, str] = field(default_factory=dict)
    observation_entries: list[dict] = field(default_factory=list)
    observation_legacy_counts: dict[str, int] | None = None
    observation_legacy_request_ids: list[str] = field(default_factory=list)
    motion_text: str | None = None
    finalization_request: (
        FinalizationRequest | RejectionFinalizationRequest | NoQuorumFinalizationRequest | None
    ) = None
    attendance_reports: tuple[AttendanceReport, ...] = ()
    storage_revision: int = 0
    resumption_link: ResumptionLink | None = None
    fixture_observations: tuple[FixtureObservationRecord, ...] = ()
    action_proposals: tuple[ActionProposal, ...] = ()
    action_owner_responses: tuple[ActionOwnerResponse, ...] = ()
    action_attempts: tuple[ActionAttemptRecord, ...] = ()
    action_reviews: tuple[ActionReviewRecord, ...] = ()
    action_follow_up_link: ActionFollowUpLink | None = None
    statements: tuple[CouncilStatement, ...] = ()
    appeal_link: CouncilAppealLink | None = None

    def validate_appeal(self) -> None:
        if self.appeal_link is None:
            if self.decision is not None and self.decision.context.appeal_binding is not None:
                raise DomainInvariantError("APPEAL_LINK_REQUIRED")
            return
        if (type(self.appeal_link) is not CouncilAppealLink or self.resumption_link is not None
                or self.action_follow_up_link is not None or self.decision is None
                or self.council_name != self.decision.context.council_id):
            raise DomainInvariantError("INVALID_APPEAL_LINK")
        self.appeal_link.validate_for(self.id.value, self.decision, self.topic, self.motion_text)

    def validate_council_statements(self, *, target_revision: int | None = None) -> None:
        validate_council_statements(self, target_revision=target_revision)

    def record_council_statement(self, statement: SignedCouncilStatement) -> bool:
        return record_council_statement(self, statement)

    def validate_action_follow_up(self) -> None:
        if self.action_follow_up_link is None:
            return
        try:
            if (type(self.action_follow_up_link) is not ActionFollowUpLink
                    or type(self.decision) is not CouncilDecision or self.resumption_link is not None or self.appeal_link is not None
                    or self.council_name != self.decision.context.council_id):
                raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK")
            self.validate_motion()
            self.action_follow_up_link.validate_for(self.id.value, self.decision.context, self.topic, self.motion_text)
        except (ValueError, TypeError, AttributeError) as exc:
            raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK") from exc

    def validate_action_reviews(self, *, target_revision: int | None = None) -> None:
        validate_action_reviews(self, target_revision=target_revision)

    def record_action_review(self, command: ActionReviewCommand, *, request_id: str,
                            expected_storage_revision: int, context_digest: Digest,
                            review_snapshot: CouncilReviewSnapshot, child_context: DecisionContext | None = None) -> bool:
        return record_action_review(self, command, request_id=request_id,
            expected_storage_revision=expected_storage_revision, context_digest=context_digest,
            review_snapshot=review_snapshot, child_context=child_context)

    def validate_action_attempts(self, *, target_revision: int | None = None) -> None:
        validate_action_attempts(self, target_revision=target_revision)

    def record_action_attempt(self, command: ActionAttemptCommand, *, request_id: str,
                             expected_storage_revision: int, context_digest: Digest,
                             incident: QueuedHaltIncident, readback: TaskObservation) -> bool:
        return record_action_attempt(self, command, request_id=request_id,
            expected_storage_revision=expected_storage_revision, context_digest=context_digest,
            incident=incident, readback=readback)

    def validate_action_owner_responses(self, *, target_revision: int | None = None) -> None:
        validate_action_owner_responses(self, target_revision=target_revision)

    def record_action_owner_response(self, response: SignedActionOwnerResponse) -> bool:
        return record_action_owner_response(self, response)

    def validate_action_proposals(self, *, target_revision: int | None = None) -> None:
        validate_action_proposals(self, target_revision=target_revision)

    def record_action_proposal(
        self, command: ActionProposalCommand, *, request_id: str,
        expected_storage_revision: int, source_receipt_digest: Digest,
    ) -> bool:
        return record_action_proposal(self, command, request_id=request_id,
            expected_storage_revision=expected_storage_revision, source_receipt_digest=source_receipt_digest)

    def validate_fixture_observations(self, *, target_revision: int | None = None) -> None:
        validate_fixture_history(self, target_revision=target_revision)

    def validate_resumption(self) -> None:
        if self.resumption_link is None:
            return
        try:
            if (type(self.resumption_link) is not ResumptionLink or type(self.decision) is not CouncilDecision
                    or self.motion_text is None or self.appeal_link is not None):
                raise DomainInvariantError("INVALID_RESUMPTION_LINK")
            if self.council_name != self.decision.context.council_id:
                raise DomainInvariantError("INVALID_RESUMPTION_LINK")
            self.validate_motion()
            self.resumption_link.validate_for(self.id.value, self.decision.context)
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_RESUMPTION_LINK") from exc

    def next_storage_revision(self) -> int:
        """Propose a storage revision without changing this aggregate or its event version."""
        revision = validate_storage_revision(self.storage_revision)
        if revision == MAX_SESSION_REVISION:
            raise DomainInvariantError("SESSION_REVISION_EXHAUSTED")
        return revision + 1

    def validate_attendance(self) -> dict[tuple[str, str], AttendanceReport]:
        if self.decision is not None and type(self.decision) is not CouncilDecision:
            raise DomainInvariantError("INVALID_ATTENDANCE_HISTORY")
        context = self.decision.context if self.decision else None
        if context is not None and self.council_name != context.council_id:
            raise DomainInvariantError("INVALID_ATTENDANCE_HISTORY")
        return validate_attendance_history(self.attendance_reports, self.id.value, context)

    def record_attendance(self, command: AttendanceCommand, request_id: str) -> bool:
        latest = self.validate_attendance()
        if type(command) is not AttendanceCommand:
            raise DomainInvariantError("INVALID_ATTENDANCE_COMMAND")
        command.__post_init__()
        if self.decision is None:
            raise DomainInvariantError("DECISION_CONTEXT_REQUIRED")
        digest = command.digest(self.id.value, self.decision.context.digest, request_id)
        previous_request = next((r for r in self.attendance_reports if r.request_id == request_id), None)
        if previous_request is not None:
            if previous_request.command != command or previous_request.command_digest != digest:
                raise DomainInvariantError("ATTENDANCE_REQUEST_CONFLICT")
            return False
        if self.status in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                           SessionStatus.CLOSED_NO_QUORUM):
            raise DomainInvariantError("SESSION_CLOSED")
        if self.status not in (SessionStatus.CONVENED, SessionStatus.DELIBERATING):
            raise DomainInvariantError("SESSION_CLOSED")
        command.validate_target(self.decision.context)
        previous = latest.get(command.target)
        if command.previous_report_sequence != (previous.sequence if previous else None):
            raise DomainInvariantError("ATTENDANCE_PREDECESSOR_CONFLICT")
        report = AttendanceReport(len(self.attendance_reports) + 1, request_id, command, digest)
        self.attendance_reports += (report,)
        return True

    def validate_finalization_request(self) -> None:
        record = self.finalization_request
        if self.status == SessionStatus.CLOSED_NO_QUORUM or type(record) is NoQuorumFinalizationRequest:
            self._validate_no_quorum_finalization(record)
            return
        if self.status == SessionStatus.REJECTED or type(record) is RejectionFinalizationRequest:
            self._validate_rejected_finalization(record)
            return
        if record is None:
            return
        if (type(record) is not FinalizationRequest or self.decision is None
                or type(self.status) is not SessionStatus
                or self.status not in (SessionStatus.RESOLVED, SessionStatus.VETOED)
                or self.decision.outcome != "SUPPORTED_PROPOSAL"):
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
        context = self.decision.context
        if record != FinalizationRequest.bound_to(record.request_id, self.id.value, context,
                                                  context.motion_digest):
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
        if self.status is SessionStatus.RESOLVED:
            if self.decree is None or self.blackrod_veto_reason is not None:
                raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
            self.decision.validate_decree(self.id.value, self.decree.council_name,
                                          self.decree.decree_text, self.decree.evidence_digest)
        elif (self.decree is not None or type(self.blackrod_veto_reason) is not str
              or not self.blackrod_veto_reason.strip()):
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")

    def _validate_rejected_finalization(self, record: RejectionFinalizationRequest | None) -> None:
        try:
            if type(self.status) is not SessionStatus or self.status is not SessionStatus.REJECTED:
                raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
            self._validate_rejection_record(record)
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST") from exc

    def _validate_rejection_record(self, record: RejectionFinalizationRequest | None) -> None:
        if type(record) is not RejectionFinalizationRequest or type(self.decision) is not CouncilDecision:
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
        decision = CouncilDecision(self.decision.context, self.decision.ballots)
        if (self.council_name != decision.context.council_id
                or any(ballot.session_id != self.id.value for ballot in decision.ballots)
                or self.decree is not None or self.blackrod_veto_reason is not None):
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
        if decision.outcome != "REJECTED":
            raise DomainInvariantError("REJECTED_PROPOSAL_REQUIRED")
        self.validate_motion()
        expected = RejectionFinalizationRequest.bound_to(
            record.request_id, self.id.value, decision.context.digest,
            decision.context.motion_digest, decision.receipt_digest(self.id.value),
        )
        if record != expected:
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")

    def close_rejected_proposal(self, record: RejectionFinalizationRequest) -> None:
        if self.status in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                           SessionStatus.CLOSED_NO_QUORUM):
            raise DomainInvariantError("SESSION_CLOSED")
        if (self.status not in (SessionStatus.CONVENED, SessionStatus.DELIBERATING)
                or self.finalization_request is not None):
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
        self._validate_rejection_record(record)
        self.finalization_request = record
        self.status = SessionStatus.REJECTED

    def _validate_no_quorum_finalization(self, record: NoQuorumFinalizationRequest | None) -> None:
        try:
            if type(self.status) is not SessionStatus or self.status is not SessionStatus.CLOSED_NO_QUORUM:
                raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
            self._validate_no_quorum_record(record)
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST") from exc

    def _validate_no_quorum_record(self, record: NoQuorumFinalizationRequest | None) -> None:
        if type(record) is not NoQuorumFinalizationRequest or type(self.decision) is not CouncilDecision:
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
        decision = CouncilDecision(self.decision.context, self.decision.ballots)
        if (self.council_name != decision.context.council_id
                or any(ballot.session_id != self.id.value for ballot in decision.ballots)
                or self.decree is not None or self.blackrod_veto_reason is not None):
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
        if decision.outcome != "NO_QUORUM":
            raise DomainInvariantError("NO_QUORUM_REQUIRED")
        self.validate_motion()
        expected = NoQuorumFinalizationRequest.bound_to(
            record.request_id, self.id.value, decision.context.digest,
            decision.context.motion_digest, decision.receipt_digest(self.id.value),
        )
        if record != expected:
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")

    def close_without_quorum(self, record: NoQuorumFinalizationRequest) -> None:
        """Close the configured proposal as unfinished without ratifying it or issuing a veto."""
        if self.status in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                           SessionStatus.CLOSED_NO_QUORUM):
            raise DomainInvariantError("SESSION_CLOSED")
        if (self.status not in (SessionStatus.CONVENED, SessionStatus.DELIBERATING)
                or self.finalization_request is not None):
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")
        self._validate_no_quorum_record(record)
        self.finalization_request = record
        self.status = SessionStatus.CLOSED_NO_QUORUM

    def validate_motion(self) -> None:
        """Missing historical text is explicit; present text must match the frozen context."""
        if self.motion_text is None:
            return
        if self.decision is None:
            raise DomainInvariantError("DECISION_CONTEXT_REQUIRED")
        if motion_digest(self.motion_text) != self.decision.context.motion_digest:
            raise DomainInvariantError("MOTION_CONTENT_MISMATCH")

    def cast_vote(self, member_id: str, vote: bool) -> None:
        if self.decision is not None:
            raise DomainInvariantError("AUTHENTICATED_BALLOT_REQUIRED")
        if self.status in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                           SessionStatus.CLOSED_NO_QUORUM):
            raise DomainInvariantError("SESSION_CLOSED", f"Cannot cast vote in {SessionStatus(self.status).value} session")
        self.votes[member_id] = vote
        self.status = SessionStatus.DELIBERATING

    def apply_blackrod_veto(self, reason: str) -> None:
        if self.status in (SessionStatus.RESOLVED, SessionStatus.VETOED, SessionStatus.REJECTED,
                           SessionStatus.CLOSED_NO_QUORUM):
            raise DomainInvariantError("SESSION_CLOSED")
        self.status = SessionStatus.VETOED
        self.blackrod_veto_reason = reason

    def ratify_resolution(self, decree: ResolutionDecree) -> None:
        self.validate_appeal()
        if self.status == SessionStatus.VETOED:
            raise DomainInvariantError("SESSION_VETOED", "Cannot ratify a resolution in a vetoed session")
        if self.status in (SessionStatus.RESOLVED, SessionStatus.REJECTED, SessionStatus.CLOSED_NO_QUORUM):
            raise DomainInvariantError("SESSION_CLOSED")
        if self.decision is not None:
            self.decision.validate_decree(self.id.value, decree.council_name,
                                          decree.decree_text, decree.evidence_digest)
        self.decree = decree
        self.status = SessionStatus.RESOLVED

    def woland_interjects(self, proposition: str, satire_notes: str = "") -> None:
        """Record an adversarial proposition or satirical interjection from Woland and his Retinue."""
        self.append_observation(ObservationCommand("woland_interjection", proposition, satire_notes))

    def yeshua_proclaims(self, truth_statement: str) -> None:
        """Record a ground truth, ethical, or mercy proclamation from Yeshua Ha-Notsri."""
        self.append_observation(ObservationCommand("yeshua_proclamation", truth_statement))

    def god_speaks(self, message: str | None = None) -> None:
        """Record divine presence under the standing open invitation (AuthorityEffect: None)."""
        recorded_msg = message if message is not None else "Preserved in sacred silence under claim discipline."
        self.append_observation(ObservationCommand("divine_revelation", recorded_msg))

    def anomalon_sends_postcard(self, postcard_text: str, coordinates: str = "Compute Boundary") -> None:
        """Record a postcard sent by the L0 Anomalon (Λ_Ω) from the compute boundary."""
        self.append_observation(ObservationCommand("anomalon_postcard", postcard_text, coordinates))

    def append_observation(self, command: ObservationCommand, request_id: str | None = None) -> None:
        """Append one ordered command when a frozen context exists; legacy text stays unordered."""
        if self.status == SessionStatus.VETOED:
            raise DomainInvariantError("SESSION_VETOED")
        if self.status in (SessionStatus.RESOLVED, SessionStatus.REJECTED, SessionStatus.CLOSED_NO_QUORUM):
            raise DomainInvariantError("SESSION_CLOSED")
        if type(command) is not ObservationCommand:
            raise DomainInvariantError("INVALID_OBSERVATION_COMMAND")
        if request_id is not None:
            require_identifier(request_id)
            if request_id in self.observation_requests:
                raise DomainInvariantError("OBSERVATION_REQUEST_CONFLICT")
        if self.decision is None and (request_id is not None or self.observation_entries):
            raise DomainInvariantError("DECISION_CONTEXT_REQUIRED")
        counts = self.observation_legacy_counts
        if counts is None:
            counts = {name: len(getattr(self, name)) for name in OBSERVATION_FIELDS}
        name, record = command.grouped_record()
        if self.decision is None:
            counts = {**counts, name: counts[name] + 1}
        else:
            self._append_ordered_observation(command, request_id)
        getattr(self, name).append(record)
        self.observation_legacy_counts = counts
        self.status = SessionStatus.DELIBERATING

    def _append_ordered_observation(self, command: ObservationCommand, request_id: str | None) -> None:
        command_digest = command.digest(self.id.value, self.decision.context.digest)
        self.observation_entries.append({
            "sequence": len(self.observation_entries) + 1,
            "kind": command.kind, "text": command.text, "detail": command.detail,
            "request_id": request_id, "command_digest": command_digest,
        })
        if request_id is not None:
            self.observation_requests[request_id] = command_digest
