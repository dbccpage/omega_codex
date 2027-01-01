"""Authenticated HTTP adapter for host-provisioned decisions. AuthorityEffect: None."""

from __future__ import annotations

import hmac
import re
import sqlite3
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Annotated, Literal

from fastapi import APIRouter, Body, HTTPException, Request
from fastapi.exceptions import RequestValidationError
from fastapi.responses import JSONResponse
from fastapi.routing import APIRoute
from pydantic import BaseModel, ConfigDict, Field, field_validator, model_validator

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_ports import ITaskReadback
from omega_engine_governance.domain.council_deliberation.action_attempt import (
    ActionAttemptCommand,
    IActionAttemptIncidentReader,
)
from omega_engine_governance.domain.council_deliberation.action_follow_up import ActionFollowUpSpec
from omega_engine_governance.domain.council_deliberation.action_owner_response import (
    SignedActionOwnerResponse,
)
from omega_engine_governance.domain.council_deliberation.action_proposal import (
    ActionProposalCommand,
)
from omega_engine_governance.domain.council_deliberation.action_review import ActionReviewCommand
from omega_engine_governance.domain.council_deliberation.attendance_report import AttendanceCommand
from omega_engine_governance.domain.council_deliberation.council_appeal import CouncilAppealCommand
from omega_engine_governance.domain.council_deliberation.council_profile import CouncilProfile
from omega_engine_governance.domain.council_deliberation.council_statement import (
    SignedCouncilStatement,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    SignedBallot,
    require_identifier,
)
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.fixture_observation import (
    FixtureObservationCommand,
    IFixtureObservationRunner,
)
from omega_engine_governance.domain.council_deliberation.observation_history import (
    observation_fields,
)
from omega_engine_governance.domain.council_deliberation.ports import (
    IActionOwnerResponseAuthenticator,
    ICouncilStatementAuthenticator,
    IVoteAuthenticator,
)
from omega_engine_governance.domain.council_deliberation.session_directory import (
    validate_session_page_request,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.swarm_control.council_vote_choice import CouncilVoteChoice
from omega_engine_governance.infrastructure.council_deliberation.action_attempt_codec import (
    action_attempts_view,
)
from omega_engine_governance.infrastructure.council_deliberation.action_follow_up_codec import (
    action_follow_up_view,
)
from omega_engine_governance.infrastructure.council_deliberation.action_proposal_codec import (
    action_proposals_view,
)
from omega_engine_governance.infrastructure.council_deliberation.action_review_codec import (
    action_reviews_view,
)
from omega_engine_governance.infrastructure.council_deliberation.appeal_codec import appeal_view
from omega_engine_governance.infrastructure.council_deliberation.attendance_codec import (
    attendance_view,
)
from omega_engine_governance.infrastructure.council_deliberation.fixture_observation_codec import (
    fixture_observations_view,
)
from omega_engine_governance.infrastructure.council_deliberation.observation_codec import (
    observation_history_view,
)
from omega_engine_governance.infrastructure.council_deliberation.resumption_codec import (
    resumption_view,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.council_deliberation.statement_codec import (
    statements_view,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    FIXTURE_RUN_FAILURE_CODES,
    CouncilDeliberationWorkflow,
)


@dataclass(frozen=True)
class DecisionApiConfig:
    """Trusted composition only. Provision the database and grants before serving requests."""

    database_path: Path
    access_token: str = field(repr=False)
    authenticator: IVoteAuthenticator = field(repr=False)
    profiles: tuple[CouncilProfile, ...] = ()
    fixture_runner: IFixtureObservationRunner | None = field(default=None, repr=False)
    owner_response_authenticator: IActionOwnerResponseAuthenticator | None = field(default=None, repr=False)
    action_attempt_reader: IActionAttemptIncidentReader | None = field(default=None, repr=False)
    action_attempt_readback: ITaskReadback | None = field(default=None, repr=False)
    statement_authenticator: ICouncilStatementAuthenticator | None = field(default=None, repr=False)

    def __post_init__(self) -> None:
        if not self.database_path.is_absolute() or not self.database_path.is_file():
            raise ValueError("An existing absolute decision database path is required")
        if (
            type(self.access_token) is not str
            or not 32 <= len(self.access_token) <= 256
            or not self.access_token.isascii()
            or any(c.isspace() for c in self.access_token)
        ):
            raise ValueError("Configure a 32-256 character ASCII operator token without whitespace")
        if not callable(getattr(self.authenticator, "verify", None)):
            raise ValueError("A host vote authenticator is required")
        if type(self.profiles) is not tuple or any(type(p) is not CouncilProfile for p in self.profiles):
            raise ValueError("An immutable tuple of council profiles is required")
        if len({p.profile_id for p in self.profiles}) != len(self.profiles):
            raise ValueError("Duplicate council profile ID")
        if self.fixture_runner is not None and not callable(getattr(self.fixture_runner, "run", None)):
            raise ValueError("A host fixture runner must provide run")
        if self.owner_response_authenticator is not None and not callable(getattr(self.owner_response_authenticator, "authorize", None)):
            raise ValueError("A host owner-response authenticator must provide authorize")
        self._validate_attempt_sources()
        self._validate_statement_source()

    def _validate_statement_source(self) -> None:
        if self.statement_authenticator is not None and not callable(getattr(self.statement_authenticator, "authorize", None)):
            raise ValueError("A host statement authenticator must provide authorize")

    def _validate_attempt_sources(self) -> None:
        if self.action_attempt_reader is not None and not callable(getattr(self.action_attempt_reader, "get", None)):
            raise ValueError("A host action-attempt incident reader must provide get")
        if self.action_attempt_readback is not None and not callable(getattr(self.action_attempt_readback, "read", None)):
            raise ValueError("A host action-attempt task readback must provide read")


def _authorize(request: Request) -> DecisionApiConfig:
    config = getattr(request.app.state, "council_decision_config", None)
    if not isinstance(config, DecisionApiConfig):
        raise HTTPException(503, detail={"code": "DECISION_API_UNCONFIGURED"})
    authorization = request.headers.get("authorization", "")
    scheme, separator, token = authorization.partition(" ")
    if not separator or scheme.lower() != "bearer" or not token:
        raise HTTPException(401, detail={"code": "OPERATOR_CREDENTIAL_REQUIRED"})
    if not hmac.compare_digest(token.encode(), config.access_token.encode()):
        raise HTTPException(403, detail={"code": "OPERATOR_CREDENTIAL_REFUSED"})
    return config


def _domain_status(code: str) -> int:
    if code in ("ACTION_ATTEMPT_SOURCE_UNAVAILABLE", "ACTION_ATTEMPT_READBACK_UNAVAILABLE"):
        return 503
    if code in ("ACTION_OWNER_RESPONSE_AUTHENTICATOR_UNAVAILABLE", "ACTION_OWNER_RESPONSE_CLOCK_INVALID",
                "STATEMENT_AUTHENTICATOR_UNAVAILABLE", "STATEMENT_CLOCK_INVALID"):
        return 503
    if code in ("ACTION_OWNER_RESPONSE_GRANT_REFUSED", "ACTION_OWNER_RESPONSE_GRANT_EXPIRED",
                "ACTION_OWNER_RESPONSE_GRANT_SCOPE_MISMATCH", "ACTION_OWNER_RESPONSE_AUTHENTICATION_FAILED",
                "STATEMENT_GRANT_REFUSED", "STATEMENT_GRANT_EXPIRED", "STATEMENT_GRANT_SCOPE_MISMATCH",
                "STATEMENT_AUTHENTICATION_FAILED"):
        return 403
    if code in FIXTURE_RUN_FAILURE_CODES:
        return 503
    if code == "SESSION_NOT_FOUND":
        return 404
    if code.startswith("INVALID_STORED_"):
        return 500
    if code.startswith(("VOTE_GRANT_", "VOTE_AUTHENTICATION_")):
        return 403
    return 409


class DecisionRoute(APIRoute):
    """Authenticate before parsing bodies; never echo credentials or raw failure details."""

    def get_route_handler(self):
        handler = super().get_route_handler()

        async def handle(request: Request):
            try:
                request.state.decision_config = _authorize(request)
                response = await handler(request)
            except RequestValidationError:
                response = JSONResponse({"detail": {"code": "INVALID_DECISION_REQUEST"}}, 422)
            except DomainInvariantError as exc:
                response = JSONResponse({"detail": {"code": exc.code}}, _domain_status(exc.code))
            except sqlite3.Error:
                response = JSONResponse({"detail": {"code": "DECISION_STORAGE_UNAVAILABLE"}}, 503)
            except HTTPException as exc:
                response = JSONResponse({"detail": exc.detail}, exc.status_code)
            response.headers["Cache-Control"] = "no-store"
            if response.status_code == 401:
                response.headers["WWW-Authenticate"] = "Bearer"
            return response

        return handle


router = APIRouter(prefix="/api/councils/meetings", route_class=DecisionRoute)
WireId = Annotated[str, Field(strict=True, min_length=1, max_length=256)]
WireDigest = Annotated[str, Field(strict=True, pattern=r"^[0-9a-f]{64}$")]


class StartRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    profile_id: WireId
    profile_digest: WireDigest
    session_id: WireId
    topic: str = Field(min_length=1, max_length=1024)
    motion_id: WireId
    motion_revision: int = Field(ge=1)
    motion_text: str = Field(min_length=1, max_length=65536)
    evidence_digest: WireDigest

    @field_validator("topic")
    @classmethod
    def validate_topic(cls, value: str) -> str:
        if not value.strip():
            raise ValueError("A nonblank title is required")
        value.encode("utf-8")
        return value


class ResumeRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    session_id: WireId
    request_id: WireId
    profile_id: WireId
    profile_digest: WireDigest
    source_context_digest: WireDigest
    source_receipt_digest: WireDigest


class AppealRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    child_session_id: WireId
    request_id: WireId
    expected_source_revision: int = Field(ge=1, lt=1 << 63)
    source_context_digest: WireDigest
    source_receipt_digest: WireDigest
    profile_id: WireId
    profile_digest: WireDigest
    route_kind: Literal["ESCALATION", "PEER_REVIEW"]
    motion_id: WireId
    topic: str = Field(min_length=1, max_length=1024)
    reason: str = Field(min_length=1, max_length=8192)
    new_evidence_text: str = Field(min_length=1, max_length=65536)

    def to_domain(self) -> CouncilAppealCommand:
        fields = self.model_dump()
        for name in ("source_context_digest", "source_receipt_digest", "profile_digest"):
            fields[name] = Digest.sha256(fields[name])
        return CouncilAppealCommand(**fields)


class BallotRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    session_id: WireId
    context_digest: WireDigest
    principal_id: WireId
    seat_id: WireId
    grant_id: WireId
    choice: Literal["AYE", "NAY", "ABSTAIN"]
    signature: WireDigest

    def to_domain(self) -> SignedBallot:
        return SignedBallot(
            self.session_id, Digest.sha256(self.context_digest), self.principal_id,
            self.seat_id, self.grant_id, CouncilVoteChoice(self.choice), self.signature,
        )


class VotesRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    ballots: list[BallotRequest] = Field(min_length=1, max_length=256)


class FinalizeRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    motion_text: str = Field(min_length=1, max_length=65536)
    request_id: WireId | None = None


class VerificationRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    context_digest: WireDigest


class RejectionRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    context_digest: WireDigest
    motion_text: str = Field(min_length=1, max_length=65536)
    request_id: WireId


class NoQuorumCloseRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    context_digest: WireDigest
    motion_text: str = Field(min_length=1, max_length=65536)
    request_id: WireId


class ActionFollowUpRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    child_session_id: WireId
    profile_id: WireId
    profile_digest: WireDigest
    topic: str = Field(min_length=1, max_length=1024)
    motion_id: WireId
    motion_revision: int = Field(ge=1, le=1)
    motion_text: str = Field(min_length=1, max_length=65536)
    evidence_digest: WireDigest

    def to_domain(self) -> ActionFollowUpSpec:
        return ActionFollowUpSpec(self.child_session_id, self.profile_id, Digest.sha256(self.profile_digest),
            self.topic, self.motion_id, self.motion_revision, self.motion_text, Digest.sha256(self.evidence_digest))


class ActionReviewRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    request_id: WireId
    expected_storage_revision: int = Field(ge=1, le=(1 << 63) - 1)
    context_digest: WireDigest
    action_id: WireId
    attempt_record_digest: WireDigest
    disposition: Literal["CLOSE", "DEFER", "FOLLOW_UP"]
    reason: str = Field(min_length=1, max_length=4096)
    previous_review_digest: WireDigest | None
    review_session_id: WireId
    review_context_digest: WireDigest
    review_receipt_digest: WireDigest
    expected_review_revision: int = Field(ge=1, le=(1 << 63) - 1)
    follow_up: ActionFollowUpRequest | None = None

    @model_validator(mode="after")
    def require_follow_up_spec(self):
        if self.disposition == "FOLLOW_UP":
            if self.follow_up is None:
                raise ValueError("Follow-up specification required")
        elif "follow_up" in self.model_fields_set:
            raise ValueError("Unexpected follow-up specification")
        return self

    def to_domain(self) -> ActionReviewCommand:
        return ActionReviewCommand(
            self.action_id, Digest.sha256(self.attempt_record_digest), self.disposition, self.reason,
            Digest.sha256(self.previous_review_digest) if self.previous_review_digest is not None else None,
            self.review_session_id, Digest.sha256(self.review_context_digest),
            Digest.sha256(self.review_receipt_digest), self.expected_review_revision,
            follow_up=self.follow_up.to_domain() if self.follow_up is not None else None,
        )


class ActionAttemptRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    request_id: WireId
    expected_storage_revision: int = Field(ge=1, le=(1 << 63) - 1)
    context_digest: WireDigest
    action_id: WireId
    attempt_id: WireId
    proposal_command_digest: WireDigest
    owner_response_digest: WireDigest
    downstream_request_id: Annotated[str, Field(pattern=r"^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$")]
    downstream_request_digest: Annotated[str, Field(pattern=r"^sha256:[0-9a-f]{64}$")]
    expected_incident_revision: int = Field(ge=1, le=(1 << 63) - 1)

    def to_domain(self) -> ActionAttemptCommand:
        return ActionAttemptCommand(
            self.action_id, self.attempt_id, Digest.sha256(self.proposal_command_digest),
            Digest.sha256(self.owner_response_digest), self.downstream_request_id,
            self.downstream_request_digest, self.expected_incident_revision,
        )


class CouncilStatementRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    schema_version: Literal["oegov-council-statement-v1"] = Field(alias="schema")
    session_id: WireId
    context_digest: WireDigest
    principal_id: WireId
    seat_id: WireId
    grant_id: WireId
    expected_storage_revision: int = Field(ge=1, le=(1 << 63) - 1)
    request_id: WireId
    kind: Literal["EVIDENCE", "QUESTION", "OPPOSITION", "REPLY"]
    text: str = Field(min_length=1, max_length=8192)
    evidence_digest: WireDigest | None
    reply_to_request_id: WireId | None
    signature: WireDigest

    def to_domain(self) -> SignedCouncilStatement:
        return SignedCouncilStatement.from_payload(self.model_dump(by_alias=True))


class ActionOwnerResponseRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    schema_version: Literal["oegov-action-owner-response-v1"] = Field(alias="schema")
    session_id: WireId
    context_digest: WireDigest
    action_id: WireId
    proposal_command_digest: WireDigest
    principal_id: WireId
    grant_id: WireId
    expected_storage_revision: int = Field(ge=1, le=(1 << 63) - 1)
    request_id: WireId
    response: Literal["ACCEPT", "DECLINE"]
    signature: WireDigest

    def to_domain(self) -> SignedActionOwnerResponse:
        return SignedActionOwnerResponse(
            self.session_id, Digest.sha256(self.context_digest), self.action_id,
            Digest.sha256(self.proposal_command_digest), self.principal_id, self.grant_id,
            self.expected_storage_revision, self.request_id, self.response, self.signature,
        )


class ActionProposalRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    context_digest: WireDigest
    source_receipt_digest: WireDigest
    request_id: WireId
    expected_storage_revision: int = Field(ge=1, le=(1 << 63) - 1)
    action_id: WireId
    proposed_owner_label: str = Field(min_length=1, max_length=256)
    description: str = Field(min_length=1, max_length=8192)
    due_condition: str = Field(min_length=1, max_length=4096)
    execution_scope: str = Field(min_length=1, max_length=8192)

    def to_domain(self) -> ActionProposalCommand:
        return ActionProposalCommand(self.action_id, self.proposed_owner_label, self.description,
                                     self.due_condition, self.execution_scope)


class AttendanceRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    context_digest: WireDigest
    request_id: WireId
    target_type: Literal["SEAT", "INVITED_GUEST"]
    target_id: WireId
    presence: Literal["PRESENT", "ABSENT", "UNKNOWN"]
    previous_report_sequence: int | None = Field(default=None, gt=0)
    note: str = Field(default="", max_length=8192)

    def to_domain(self) -> AttendanceCommand:
        return AttendanceCommand(self.target_type, self.target_id, self.presence,
                                 self.previous_report_sequence, self.note)


class ObservationTextRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    context_digest: WireDigest
    text: str = Field(min_length=1, max_length=65536)
    request_id: WireId | None = None

    def detail(self) -> str | None:
        return None


class FixtureObservationRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    context_digest: WireDigest
    expected_storage_revision: int = Field(ge=1)
    request_id: WireId
    evidence_text: str = Field(max_length=65536)

    def to_domain(self) -> FixtureObservationCommand:
        return FixtureObservationCommand(
            Digest.sha256(self.context_digest), self.expected_storage_revision,
            self.request_id, self.evidence_text,
        )


class WolandObservationRequest(ObservationTextRequest):
    kind: Literal["woland_interjection"]
    satire_notes: str = Field(default="", max_length=8192)

    def detail(self) -> str:
        return self.satire_notes


class YeshuaObservationRequest(ObservationTextRequest):
    kind: Literal["yeshua_proclamation"]


class DivineObservationRequest(ObservationTextRequest):
    kind: Literal["divine_revelation"]


class PostcardObservationRequest(ObservationTextRequest):
    kind: Literal["anomalon_postcard"]
    coordinates: str = Field(default="Compute Boundary", max_length=8192)

    def detail(self) -> str:
        return self.coordinates


ObservationRequest = Annotated[
    WolandObservationRequest | YeshuaObservationRequest | DivineObservationRequest
    | PostcardObservationRequest,
    Body(discriminator="kind"),
]


@contextmanager
def _runtime(request: Request, session_id: str | None = None):
    if session_id is not None:
        require_identifier(session_id)
    config = request.state.decision_config
    if not config.database_path.is_file():
        raise HTTPException(503, detail={"code": "DECISION_STORAGE_UNAVAILABLE"})
    # Construct, use and close on this endpoint's worker thread, never in a yield dependency.
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        yield store, CouncilDeliberationWorkflow(
            store, uow, authenticator=config.authenticator, fixture_runner=config.fixture_runner,
            owner_response_authenticator=config.owner_response_authenticator,
            action_attempt_reader=config.action_attempt_reader, action_attempt_readback=config.action_attempt_readback,
            statement_authenticator=config.statement_authenticator,
        )
    finally:
        uow.close()


def _view(session: DeliberationSession | None) -> dict:
    if session is None:
        raise DomainInvariantError("SESSION_NOT_FOUND")
    decision = session.decision
    if decision is None:
        raise DomainInvariantError("DECISION_CONTEXT_REQUIRED")
    session.validate_finalization_request()
    decree = session.decree
    return {
        "session_id": session.id.value,
        "storage_revision": session.storage_revision,
        "topic": session.topic,
        "motion_text": session.motion_text,
        "status": session.status.value,
        "context": decision.context.to_payload(),
        "context_digest": decision.context.digest.value,
        "ballots": [
            {"seat_id": b.seat_id, "principal_id": b.principal_id, "choice": b.choice.value}
            for b in decision.ballots
        ],
        "outcome": decision.outcome,
        "observations": observation_fields(session),
        "observation_history": observation_history_view(session),
        "attendance": attendance_view(session),
        "statements": statements_view(session),
        "resumption_link": resumption_view(session),
        "action_follow_up_link": action_follow_up_view(session),
        "appeal_link": appeal_view(session),
        "fixture_observations": fixture_observations_view(session),
        "action_proposals": action_proposals_view(session),
        "action_attempts": action_attempts_view(session),
        "action_reviews": action_reviews_view(session),
        "decree": None if decree is None else {
            "text": decree.decree_text,
            "receipt_digest": decree.evidence_digest.value,
        },
        "rejection": {"receipt_digest": session.finalization_request.decision_receipt_digest.value}
        if session.status is SessionStatus.REJECTED else None,
        "no_quorum_close": {"receipt_digest": session.finalization_request.decision_receipt_digest.value}
        if session.status is SessionStatus.CLOSED_NO_QUORUM else None,
        "authority_effect": "None",
    }


def _directory_query(request: Request) -> tuple[int, str | None]:
    pairs = request.query_params.multi_items()
    fields = dict(pairs)
    if len(pairs) != len(fields) or fields.keys() - {"limit", "cursor"}:
        raise HTTPException(422, detail={"code": "INVALID_DECISION_REQUEST"})
    raw_limit = fields.get("limit", "20")
    if re.fullmatch(r"[1-9][0-9]?", raw_limit) is None:
        raise HTTPException(422, detail={"code": "INVALID_DECISION_REQUEST"})
    limit, cursor = int(raw_limit), fields.get("cursor")
    try:
        validate_session_page_request(limit, cursor)
    except DomainInvariantError as exc:
        raise HTTPException(422, detail={"code": "INVALID_DECISION_REQUEST"}) from exc
    return limit, cursor


@router.get("")
def list_meetings(request: Request) -> dict:
    limit, cursor = _directory_query(request)
    with _runtime(request) as (store, _):
        page = store.list_page(limit=limit, after_session_id=cursor)
    return {
        "items": [summary.to_payload() for summary in page.items],
        "next_cursor": page.next_cursor,
        "authority_effect": "None",
    }


@router.get("/profiles")
def get_profiles(request: Request) -> dict:
    return {
        "profiles": [{**p.to_payload(), "profile_digest": p.digest.value}
                     for p in request.state.decision_config.profiles],
        "authority_effect": "None",
    }


@router.post("/configured", status_code=201)
def start_configured_session(body: StartRequest, request: Request) -> dict:
    require_identifier(body.profile_id)
    profile = next((p for p in request.state.decision_config.profiles
                    if p.profile_id == body.profile_id), None)
    if profile is None:
        raise DomainInvariantError("COUNCIL_PROFILE_NOT_FOUND")
    if profile.digest.value != body.profile_digest:
        raise DomainInvariantError("COUNCIL_PROFILE_CHANGED")
    context = profile.context_for(body.motion_id, body.motion_revision, body.motion_text,
                                  Digest.sha256(body.evidence_digest))
    with _runtime(request, body.session_id) as (_, workflow):
        return _view(workflow.convene_session(
            profile.council_id, body.topic, body.session_id,
            context=context, motion_text=body.motion_text,
        ))


@router.post("/{session_id:path}/appeal", status_code=201)
@router.post("/appeal", status_code=201)
def appeal_council_decision(session_id: str, body: AppealRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.appeal_decision(session_id, body.to_domain(),
                                            profiles=request.state.decision_config.profiles))


@router.post("/{session_id:path}/resume", status_code=201)
@router.post("/resume", status_code=201)
def resume_unfinished_motion(session_id: str, body: ResumeRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.resume_unfinished_motion(
            session_id,
            child_session_id=body.session_id,
            source_context_digest=Digest.sha256(body.source_context_digest),
            source_receipt_digest=Digest.sha256(body.source_receipt_digest),
            profile_id=body.profile_id,
            profile_digest=Digest.sha256(body.profile_digest),
            request_id=body.request_id,
            profiles=request.state.decision_config.profiles,
        ))


@router.get("/{session_id:path}/decision")
@router.get("/decision")
def get_decision(session_id: str, request: Request) -> dict:
    with _runtime(request, session_id) as (store, _):
        return _view(store.get(session_id))


@router.post("/{session_id:path}/votes")
@router.post("/votes")
def submit_votes(session_id: str, body: VotesRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.record_votes(session_id, tuple(b.to_domain() for b in body.ballots)))


@router.post("/{session_id:path}/decision")
@router.post("/decision")
def finalize_decision(session_id: str, body: FinalizeRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.ratify_decree(session_id, body.motion_text, request_id=body.request_id))


@router.post("/{session_id:path}/rejection")
@router.post("/rejection")
def close_rejected_proposal(session_id: str, body: RejectionRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.close_rejected_proposal(
            session_id, Digest.sha256(body.context_digest), body.motion_text, request_id=body.request_id,
        ))


@router.post("/{session_id:path}/no-quorum")
@router.post("/no-quorum")
def close_without_quorum(session_id: str, body: NoQuorumCloseRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.close_without_quorum(
            session_id, Digest.sha256(body.context_digest), body.motion_text, request_id=body.request_id,
        ))


@router.post("/{session_id:path}/statements")
@router.post("/statements")
def record_council_statement(session_id: str, body: CouncilStatementRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.record_council_statement(session_id, body.to_domain()))


@router.post("/{session_id:path}/action-reviews")
@router.post("/action-reviews")
def record_action_review(session_id: str, body: ActionReviewRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.record_action_review(
            session_id, Digest.sha256(body.context_digest), body.to_domain(), request_id=body.request_id,
            expected_storage_revision=body.expected_storage_revision,
            profiles=request.state.decision_config.profiles,
        ))


@router.post("/{session_id:path}/action-attempts")
@router.post("/action-attempts")
def record_action_attempt(session_id: str, body: ActionAttemptRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.record_action_attempt(
            session_id, Digest.sha256(body.context_digest), body.to_domain(), request_id=body.request_id,
            expected_storage_revision=body.expected_storage_revision,
        ))


@router.post("/{session_id:path}/action-owner-responses")
@router.post("/action-owner-responses")
def record_action_owner_response(session_id: str, body: ActionOwnerResponseRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.record_action_owner_response(session_id, body.to_domain()))


@router.post("/{session_id:path}/action-proposals")
@router.post("/action-proposals")
def record_action_proposal(session_id: str, body: ActionProposalRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.record_action_proposal(
            session_id, Digest.sha256(body.context_digest), body.to_domain(), request_id=body.request_id,
            expected_storage_revision=body.expected_storage_revision,
            source_receipt_digest=Digest.sha256(body.source_receipt_digest),
        ))


@router.post("/{session_id:path}/attendance")
@router.post("/attendance")
def record_attendance(session_id: str, body: AttendanceRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.record_attendance(
            session_id, Digest.sha256(body.context_digest), body.to_domain(), request_id=body.request_id,
        ))


@router.post("/{session_id:path}/observations")
@router.post("/observations")
def record_observation(session_id: str, body: ObservationRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.record_observation(
            session_id, Digest.sha256(body.context_digest), body.kind, body.text, body.detail(),
            request_id=body.request_id,
        ))


@router.post("/{session_id:path}/fixture-observations")
@router.post("/fixture-observations")
def run_fixture_observation(session_id: str, body: FixtureObservationRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        return _view(workflow.run_fixture_observation(session_id, body.to_domain()))


@router.post("/{session_id:path}/verification")
@router.post("/verification")
def verify_recorded_proposal(session_id: str, body: VerificationRequest, request: Request) -> dict:
    with _runtime(request, session_id) as (_, workflow):
        digest = workflow.verify_recorded_proposal(session_id, Digest.sha256(body.context_digest))
        return {
            "session_id": session_id, "context_digest": body.context_digest,
            "receipt_digest": digest.value, "outcome": "SUPPORTED_PROPOSAL",
            "authority_effect": "None",
        }
