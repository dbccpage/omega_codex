"""Production-bound decision, authentication and persistence controls. AuthorityEffect: None."""

import hashlib
import hmac
import json
import sqlite3
from dataclasses import replace
from datetime import datetime, timedelta, timezone
from fractions import Fraction

import pytest

from omega_engine_governance.domain.council_deliberation.decision import (
    STANDARD_POLICY,
    CouncilSeat,
    DecisionContext,
    SeatRole,
    SignedBallot,
)
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.swarm_control.council_vote_choice import CouncilVoteChoice
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
    SeatGrant,
)
from omega_engine_governance.infrastructure.council_deliberation.in_memory_session_store import (
    InMemorySessionStore,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

NOW = datetime(2026, 10, 11, tzinfo=timezone.utc)
MOTION = "Supports a bounded implementation under declared assumptions."
SID = "decision-test"


def digest(text):
    return Digest.sha256(hashlib.sha256(text.encode()).hexdigest())


def context_for(text=MOTION):
    return DecisionContext(
        council_id="LogosTechne",
        roster_revision="roster-1",
        seats=(
            CouncilSeat("A", Fraction(2)),
            CouncilSeat("B", Fraction(1)),
            CouncilSeat("C", Fraction(1)),
            CouncilSeat("Blackrod", Fraction(0), SeatRole.BLACKROD),
            CouncilSeat("observer", Fraction(0), SeatRole.OBSERVER),
        ),
        motion_id="motion-1",
        motion_revision=1,
        motion_digest=digest(text),
        evidence_digest=digest("fixture evidence"),
        contract_digest=digest("fixture contract"),
        policy_id=STANDARD_POLICY,
    )


def grants_for(context, session_id=SID):
    # Known test credentials, never production keys. Include valid credentials for
    # an outsider and observers to prove authentication alone cannot admit a vote.
    return tuple(
        SeatGrant(
            "grant-" + seat,
            "principal-" + seat,
            seat,
            session_id,
            context.digest,
            NOW + timedelta(hours=1),
            hashlib.sha256(("test-only-key-" + seat).encode()).digest(),
        )
        for seat in ("A", "B", "C", "Blackrod", "observer", "foreign")
    )


def ballot(grant, choice="AYE", **changes):
    # Independent wire construction: do not use the implementation's signing helper.
    payload = {
        "scheme": "oegov-ballot-hmac-sha256-v1",
        "session_id": grant.session_id,
        "context_digest": grant.context_digest.value,
        "principal_id": grant.principal_id,
        "seat_id": grant.seat_id,
        "grant_id": grant.grant_id,
        "choice": choice,
    }
    wire = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    signed = SignedBallot(
        grant.session_id,
        grant.context_digest,
        grant.principal_id,
        grant.seat_id,
        grant.grant_id,
        CouncilVoteChoice(choice),
        hmac.digest(grant.key, wire, "sha256").hex(),
    )
    return replace(signed, **changes)


@pytest.fixture(params=["sqlite", "memory"])
def runtime(request, tmp_path):
    context = context_for()
    grants = grants_for(context)
    uow = SqliteGovernanceUnitOfWork(str(tmp_path / "governance.sqlite"))
    store = SqliteSessionStore(uow) if request.param == "sqlite" else InMemorySessionStore()
    auth = ConfiguredVoteAuthenticator(grants, clock=lambda: NOW)
    workflow = CouncilDeliberationWorkflow(store, uow, authenticator=auth)
    workflow.convene_session("LogosTechne", "Bounded proposal", SID, context=context)
    yield workflow, store, auth, grants, uow
    uow.close()


# Independent hand-derived table for seated weight E=4; ABSTAIN remains in P.
@pytest.mark.parametrize(
    "choices,expected",
    [
        (("AYE",), "NO_QUORUM"),  # P=2, Y=2
        (("AYE", "NAY"), "SUPPORTED_PROPOSAL"),  # P=3, Y=2
        (("ABSTAIN", "AYE"), "REJECTED"),  # P=3, Y=1
        (("AYE", "NAY", "NAY"), "REJECTED"),  # P=4, Y=2: tie
        (("NAY", "NAY", "NAY"), "REJECTED"),  # all negative
        (("ABSTAIN", "ABSTAIN", "ABSTAIN"), "REJECTED"),
        (("AYE", "AYE", "AYE"), "SUPPORTED_PROPOSAL"),
    ],
)
def test_independent_vote_table_through_workflow(runtime, choices, expected):
    workflow, store, _, grants, _ = runtime
    workflow.record_votes(
        SID, tuple(ballot(grant, choice) for grant, choice in zip(grants, choices))
    )
    saved = store.get(SID)
    if expected == "SUPPORTED_PROPOSAL":
        resolved = workflow.ratify_decree(SID, MOTION, passed=True)
        assert resolved.status is SessionStatus.RESOLVED
        assert resolved.decree.evidence_digest != digest(MOTION)
        assert store.get(SID).decree.evidence_digest == resolved.decree.evidence_digest
    else:
        with pytest.raises(DomainInvariantError, match="DECREE_NOT_PASSED"):
            workflow.ratify_decree(SID, MOTION, passed=True)
        assert store.get(SID).decree is None
    assert saved.decision.outcome == expected


@pytest.mark.parametrize("seat_index", [3, 4, 5])
def test_authenticated_observer_blackrod_and_foreign_votes_refused(runtime, seat_index):
    workflow, store, _, grants, _ = runtime
    with pytest.raises(DomainInvariantError, match="INELIGIBLE_VOTER"):
        workflow.record_votes(SID, (ballot(grants[0]), ballot(grants[seat_index])))
    assert store.get(SID).decision.ballots == ()
    assert store.get(SID).status is SessionStatus.CONVENED


@pytest.mark.parametrize(
    "mutation,code",
    [
        ({"signature": "0" * 64}, "VOTE_AUTHENTICATION_FAILED"),
        ({"choice": CouncilVoteChoice.NAY}, "VOTE_AUTHENTICATION_FAILED"),
        ({"principal_id": "forged-principal"}, "VOTE_GRANT_SCOPE_MISMATCH"),
        ({"grant_id": "unknown"}, "VOTE_GRANT_REFUSED"),
        ({"context_digest": digest("other context")}, "BALLOT_CONTEXT_MISMATCH"),
        ({"session_id": "other-session"}, "BALLOT_SESSION_MISMATCH"),
    ],
)
def test_valid_first_invalid_second_batch_is_atomic(runtime, mutation, code):
    workflow, store, _, grants, _ = runtime
    with pytest.raises(DomainInvariantError, match=code):
        workflow.record_votes(SID, (ballot(grants[0]), replace(ballot(grants[1]), **mutation)))
    assert store.get(SID).decision.ballots == ()


def test_duplicate_and_conflicting_revotes_refused(runtime):
    workflow, store, _, grants, _ = runtime
    first = ballot(grants[0])
    with pytest.raises(DomainInvariantError, match="DUPLICATE_VOTE"):
        workflow.record_votes(SID, (first, first))
    assert store.get(SID).decision.ballots == ()
    workflow.record_votes(SID, (first,))
    with pytest.raises(DomainInvariantError, match="DUPLICATE_VOTE"):
        workflow.record_votes(SID, (ballot(grants[0], "NAY"),))
    assert store.get(SID).decision.ballots == (first,)


def test_revoked_and_expired_grants_refused_at_admission(runtime):
    workflow, store, auth, grants, uow = runtime
    auth.revoke(grants[0].grant_id)
    with pytest.raises(DomainInvariantError, match="VOTE_GRANT_REFUSED"):
        workflow.record_votes(SID, (ballot(grants[0]),))
    expired = ConfiguredVoteAuthenticator(grants, clock=lambda: NOW + timedelta(hours=1))
    workflow = CouncilDeliberationWorkflow(store, uow, authenticator=expired)
    with pytest.raises(DomainInvariantError, match="VOTE_GRANT_EXPIRED"):
        workflow.record_votes(SID, (ballot(grants[1]),))
    assert store.get(SID).decision.ballots == ()


def test_missing_authenticator_and_raw_votes_refused(runtime):
    workflow, store, _, grants, uow = runtime
    with pytest.raises(DomainInvariantError, match="AUTHENTICATED_BALLOT_REQUIRED"):
        workflow.record_votes(SID, {"A": True})
    unconfigured = CouncilDeliberationWorkflow(store, uow)
    with pytest.raises(DomainInvariantError, match="VOTE_AUTHENTICATOR_REQUIRED"):
        unconfigured.record_votes(SID, (ballot(grants[0]),))


@pytest.mark.parametrize("failure", ["missing", "revoked", "expired"])
def test_credentials_must_still_be_valid_at_decision(runtime, failure):
    workflow, store, auth, grants, uow = runtime
    workflow.record_votes(SID, (ballot(grants[0]), ballot(grants[1])))
    if failure == "missing":
        auth = None
    elif failure == "revoked":
        auth.revoke(grants[0].grant_id)
    else:
        auth = ConfiguredVoteAuthenticator(grants, clock=lambda: NOW + timedelta(hours=2))
    workflow = CouncilDeliberationWorkflow(store, uow, authenticator=auth)
    with pytest.raises(DomainInvariantError, match="VOTE_"):
        workflow.ratify_decree(SID, MOTION)
    assert store.get(SID).status is SessionStatus.DELIBERATING
    assert store.get(SID).decree is None


def test_reuse_changed_motion_and_closed_session_refused(runtime):
    workflow, store, _, grants, _ = runtime
    workflow.record_votes(SID, (ballot(grants[0]), ballot(grants[1])))
    original = store.get(SID).decision
    changed = replace(original.context, motion_revision=2, motion_digest=digest("changed"))
    with pytest.raises(DomainInvariantError, match="SESSION_ALREADY_EXISTS"):
        workflow.convene_session("LogosTechne", "Changed", SID, context=changed)
    with pytest.raises(DomainInvariantError, match="MOTION_CONTENT_MISMATCH"):
        workflow.ratify_decree(SID, "changed")
    assert store.get(SID).decision == original
    workflow.ratify_decree(SID, MOTION)
    for action in (
        lambda: workflow.ratify_decree(SID, MOTION),
        lambda: workflow.record_votes(SID, (ballot(grants[2]),)),
        lambda: workflow.veto_session(SID, "late veto"),
    ):
        with pytest.raises(DomainInvariantError, match="SESSION_CLOSED"):
            action()


@pytest.mark.parametrize("alias", [" decision-test", "decision-test ", ""])
def test_session_id_alias_cannot_replace_existing_snapshot(runtime, alias):
    workflow, store, _, _, _ = runtime
    before = store.get(SID).decision
    with pytest.raises(DomainInvariantError):
        workflow.convene_session(
            "LogosTechne", "Replacement", alias, context=context_for("changed")
        )
    assert store.get(SID).decision == before


def test_raw_aggregate_cannot_bypass_configured_decision(runtime):
    from omega_engine_governance.domain.council_deliberation.resolution_decree import (
        ResolutionDecree,
    )

    _, store, _, _, _ = runtime
    session = store.get(SID)
    with pytest.raises(DomainInvariantError, match="AUTHENTICATED_BALLOT_REQUIRED"):
        session.cast_vote("A", True)
    with pytest.raises(DomainInvariantError, match="INVALID_DECISION_DECREE"):
        session.ratify_resolution(ResolutionDecree("LogosTechne", MOTION, digest(MOTION)))


def test_legacy_passed_false_can_only_refuse(runtime):
    workflow, store, _, grants, _ = runtime
    workflow.record_votes(SID, (ballot(grants[0]), ballot(grants[1])))
    with pytest.raises(DomainInvariantError, match="DECREE_NOT_PASSED"):
        workflow.ratify_decree(SID, MOTION, passed=False)
    assert store.get(SID).status is SessionStatus.DELIBERATING


def test_blackrod_hype_veto_persists_and_count_cannot_override_policy(tmp_path):
    text = "This proposal proves flawless performance."
    context = context_for(text)
    grants = grants_for(context)
    uow = SqliteGovernanceUnitOfWork(str(tmp_path / "veto.sqlite"))
    store = SqliteSessionStore(uow)
    workflow = CouncilDeliberationWorkflow(
        store,
        uow,
        BlackrodActiveInterceptor(min_quorum=99),
        authenticator=ConfiguredVoteAuthenticator(grants, clock=lambda: NOW),
    )
    workflow.convene_session("LogosTechne", "Proposal", SID, context=context)
    workflow.record_votes(SID, (ballot(grants[0]), ballot(grants[1])))
    with pytest.raises(DomainInvariantError, match="CLAIM_DISCIPLINE_BREACH"):
        workflow.ratify_decree(SID, text)
    assert store.get(SID).status is SessionStatus.VETOED
    uow.close()


def test_reopen_sqlite_recomputes_frozen_decision(tmp_path):
    path = str(tmp_path / "reopen.sqlite")
    context = context_for()
    grants = grants_for(context)
    uow = SqliteGovernanceUnitOfWork(path)
    store = SqliteSessionStore(uow)
    workflow = CouncilDeliberationWorkflow(
        store, uow, authenticator=ConfiguredVoteAuthenticator(grants, clock=lambda: NOW)
    )
    workflow.convene_session("LogosTechne", "Proposal", SID, context=context)
    workflow.record_votes(SID, (ballot(grants[0]), ballot(grants[1], "NAY")))
    before = store.get(SID).decision
    uow.close()
    reopened = SqliteGovernanceUnitOfWork(path)
    store = SqliteSessionStore(reopened)
    assert store.get(SID).decision == before
    assert store.get(SID).decision.outcome == "SUPPORTED_PROPOSAL"
    workflow = CouncilDeliberationWorkflow(
        store, reopened, authenticator=ConfiguredVoteAuthenticator(grants, clock=lambda: NOW)
    )
    resolved = workflow.ratify_decree(SID, MOTION)
    assert resolved.decree.evidence_digest == before.receipt_digest(SID)
    raw = reopened.connection.execute("SELECT decision_json FROM council_sessions").fetchone()[0]
    assert "test-only-key" not in raw
    assert all(grant.key.hex() not in raw for grant in grants)
    reopened.close()


def test_preexisting_database_migrates_without_inventing_context(tmp_path):
    path = str(tmp_path / "legacy.sqlite")
    with sqlite3.connect(path) as conn:
        conn.execute("""CREATE TABLE council_sessions (
            session_id TEXT PRIMARY KEY NOT NULL, council_name TEXT NOT NULL,
            topic TEXT NOT NULL, status TEXT NOT NULL, votes_json TEXT NOT NULL,
            decree_json TEXT, blackrod_veto_reason TEXT, version INTEGER NOT NULL DEFAULT 1,
            created_at TEXT NOT NULL, updated_at TEXT NOT NULL)""")
        conn.execute(
            "INSERT INTO council_sessions VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (
                SID,
                "LogosTechne",
                "Legacy",
                "DELIBERATING",
                '{"A":true}',
                None,
                None,
                1,
                NOW.isoformat(),
                NOW.isoformat(),
            ),
        )
    uow = SqliteGovernanceUnitOfWork(path)
    store = SqliteSessionStore(uow)
    assert store.get(SID).decision is None
    workflow = CouncilDeliberationWorkflow(store, uow)
    with pytest.raises(DomainInvariantError, match="DECISION_CONTEXT_REQUIRED"):
        workflow.ratify_decree(SID, MOTION)
    assert store.get(SID).votes == {"A": True}
    uow.close()


def test_recusal_retains_seated_weight_and_is_not_eligible(tmp_path):
    base = context_for()
    context = replace(
        base, seats=tuple(replace(s, recused=True) if s.seat_id == "A" else s for s in base.seats)
    )
    grants = grants_for(context)
    uow = SqliteGovernanceUnitOfWork(str(tmp_path / "recusal.sqlite"))
    store = SqliteSessionStore(uow)
    workflow = CouncilDeliberationWorkflow(
        store, uow, authenticator=ConfiguredVoteAuthenticator(grants, clock=lambda: NOW)
    )
    workflow.convene_session("LogosTechne", "Recusal", SID, context=context)
    with pytest.raises(DomainInvariantError, match="INELIGIBLE_VOTER"):
        workflow.record_votes(SID, (ballot(grants[0]),))
    workflow.record_votes(SID, (ballot(grants[1]), ballot(grants[2])))
    assert store.get(SID).decision.outcome == "NO_QUORUM"
    with pytest.raises(DomainInvariantError, match="NO_QUORUM"):
        workflow.ratify_decree(SID, MOTION)
    uow.close()


def test_persisted_choice_edit_cannot_bypass_signature_verification(tmp_path):
    uow = SqliteGovernanceUnitOfWork(str(tmp_path / "edited-votes.sqlite"))
    context = context_for()
    grants = grants_for(context)
    store = SqliteSessionStore(uow)
    workflow = CouncilDeliberationWorkflow(
        store, uow, authenticator=ConfiguredVoteAuthenticator(grants, clock=lambda: NOW)
    )
    workflow.convene_session("LogosTechne", "Proposal", SID, context=context)
    workflow.record_votes(SID, tuple(ballot(grant, "NAY") for grant in grants[:3]))
    raw = json.loads(
        uow.connection.execute("SELECT decision_json FROM council_sessions").fetchone()[0]
    )
    raw["ballots"][0]["choice"] = "AYE"
    raw["ballots"][1]["choice"] = "AYE"
    with uow:
        uow.connection.execute("UPDATE council_sessions SET decision_json=?", (json.dumps(raw),))
    with pytest.raises(DomainInvariantError, match="VOTE_AUTHENTICATION_FAILED"):
        workflow.ratify_decree(SID, MOTION)
    assert store.get(SID).decree is None
    uow.close()


@pytest.mark.parametrize(
    "field,value",
    [
        ("decree_text", "A different proposal"),
        ("council_name", "AnotherCouncil"),
        ("evidence_digest", "1" * 64),
    ],
)
def test_persisted_decree_must_match_decision(tmp_path, field, value):
    uow = SqliteGovernanceUnitOfWork(str(tmp_path / "edited-decree.sqlite"))
    context = context_for()
    grants = grants_for(context)
    store = SqliteSessionStore(uow)
    workflow = CouncilDeliberationWorkflow(
        store, uow, authenticator=ConfiguredVoteAuthenticator(grants, clock=lambda: NOW)
    )
    workflow.convene_session("LogosTechne", "Proposal", SID, context=context)
    workflow.record_votes(SID, (ballot(grants[0]), ballot(grants[1])))
    workflow.ratify_decree(SID, MOTION)
    raw = json.loads(
        uow.connection.execute("SELECT decree_json FROM council_sessions").fetchone()[0]
    )
    raw[field] = value
    with uow:
        uow.connection.execute("UPDATE council_sessions SET decree_json=?", (json.dumps(raw),))
    with pytest.raises(DomainInvariantError, match="INVALID_STORED_DECREE"):
        store.get(SID)
    uow.close()
