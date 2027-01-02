"""Durable rejected-proposal closure controls. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
import sqlite3
from contextlib import closing
from dataclasses import replace
from datetime import timedelta
from fractions import Fraction

import pytest

from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilSeat,
    DecisionContext,
)
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.frontend.api import council_decisions as api
from omega_engine_governance.frontend.api.council_decisions import DecisionApiConfig
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
    SeatGrant,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

SID = "rejected-close"
BASE = f"/api/councils/meetings/{SID}"
MOTION = "Reject this bounded proposal."


def _digest(text):
    return Digest.sha256(hashlib.sha256(text.encode()).hexdigest())


def _host(path, *, sid=SID, motion=MOTION):
    context = DecisionContext(
        council_id="LogosTechne", roster_revision="rejection-roster-1",
        seats=tuple(CouncilSeat(seat, Fraction(1)) for seat in ("A", "B", "C")),
        motion_id="rejection-motion", motion_revision=1, motion_digest=_digest(motion),
        evidence_digest=_digest("bounded evidence"), contract_digest=_digest("rejection contract"),
        policy_id="standard-proposal-v1",
    )
    grants = tuple(SeatGrant(
        f"grant-{seat}", f"principal-{seat}", seat, sid, context.digest,
        http.NOW + timedelta(hours=1), hashlib.sha256(f"test-only-key-{seat}".encode()).digest(),
    ) for seat in ("A", "B", "C"))
    auth = ConfiguredVoteAuthenticator(grants, clock=lambda: http.NOW)
    uow = SqliteGovernanceUnitOfWork(str(path))
    try:
        CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow, authenticator=auth).convene_session(
            "LogosTechne", "Three-seat rejection", sid, context=context, motion_text=motion,
        )
    finally:
        uow.close()
    config = DecisionApiConfig(path, http.TOKEN, auth)
    return http.client_for(config), config, grants, context


@pytest.fixture
def rejection_case(tmp_path):
    return _host(tmp_path / "rejection.sqlite")


def _body(context, **changes):
    return {"context_digest": context.digest.value, "motion_text": MOTION,
            "request_id": "reject-once", **changes}


def _votes(client, grants, choices=("NAY", "NAY"), *, sid=SID):
    ballots = [http.ballot(grant, choice) for grant, choice in zip(grants, choices, strict=False)]
    response = client.post(f"/api/councils/meetings/{sid}/votes", headers=http.HEADERS,
                           json={"ballots": ballots})
    assert response.status_code == 200, response.text
    return ballots


def _close(client, context, *, query=False, sid=SID, **changes):
    url = "/api/councils/meetings/rejection" if query else f"/api/councils/meetings/{sid}/rejection"
    return client.post(url, params={"session_id": sid} if query else None,
                       headers=http.HEADERS, json=_body(context, **changes))


def _read(client):
    response = client.get(BASE + "/decision", headers=http.HEADERS)
    assert response.status_code == 200, response.text
    return response.json()


def _snapshot(path):
    with closing(sqlite3.connect(path)) as connection:
        connection.row_factory = sqlite3.Row
        return {
            table: [dict(row) for row in connection.execute(f"SELECT * FROM {table} ORDER BY rowid")]
            for table in ("council_sessions", "governance_events", "governance_outbox")
        }


def _row(path, sid=SID):
    with closing(sqlite3.connect(path)) as connection:
        connection.row_factory = sqlite3.Row
        return dict(connection.execute(
            "SELECT * FROM council_sessions WHERE session_id = ?", (sid,),
        ).fetchone())


def _change_row(path, **changes):
    with closing(sqlite3.connect(path)) as connection:
        connection.execute(
            f"UPDATE council_sessions SET {', '.join(name + ' = ?' for name in changes)} "
            "WHERE session_id = ?", (*changes.values(), SID),
        )
        connection.commit()


def _hash(payload):
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    return hashlib.sha256(raw).hexdigest()


def _expected_context():
    # Literal policy and seat identities keep the receipt oracle independent of domain serializers.
    return _hash({
        "context": {
            "council_id": "LogosTechne", "roster_revision": "rejection-roster-1",
            "seats": [{"seat_id": seat, "weight": [1, 1], "role": "VOTER", "recused": False}
                      for seat in ("A", "B", "C")],
            "motion_id": "rejection-motion", "motion_revision": 1,
            "motion_digest": hashlib.sha256(MOTION.encode()).hexdigest(),
            "evidence_digest": hashlib.sha256(b"bounded evidence").hexdigest(),
            "contract_digest": hashlib.sha256(b"rejection contract").hexdigest(),
            "policy_id": "standard-proposal-v1",
        },
        "policy": {
            "id": "standard-proposal-v1",
            "quorum": "2 * participating_weight > seated_voting_weight",
            "approval": "2 * aye_weight > participating_weight",
            "abstentions": "participate without affirmative weight",
            "recusals": "cannot vote; retain seated voting weight", "authority_effect": "None",
        },
    })


def _expected_metadata(ballots):
    context_digest = _expected_context()
    receipt = _hash({
        "schema": "oegov-standard-decision-v1", "session_id": SID,
        "context_digest": context_digest, "outcome": "REJECTED", "authority_effect": "None",
        "ballots": [{"scheme": "oegov-ballot-hmac-sha256-v1", **ballot}
                    for ballot in sorted(ballots, key=lambda ballot: ballot["seat_id"])],
    })
    command = _hash({
        "schema": "oegov-finalization-command-v2", "kind": "CLOSE_REJECTED",
        "request_id": "reject-once", "session_id": SID, "context_digest": context_digest,
        "motion_digest": hashlib.sha256(MOTION.encode()).hexdigest(),
        "decision_receipt_digest": receipt,
    })
    return {"schema": "oegov-finalization-request-v2", "kind": "CLOSE_REJECTED",
            "request_id": "reject-once", "command_digest": command,
            "decision_receipt_digest": receipt}


def _refusal(response, code, status=409):
    assert response.status_code == status, response.text
    assert response.json() == {"detail": {"code": code}}
    assert response.headers["Cache-Control"] == "no-store"


def _forbidden(*args, **kwargs):
    pytest.fail("Rejection audited, or historical replay authenticated or saved")


def _observation(context, **changes):
    return {"context_digest": context.digest.value, "kind": "woland_interjection",
            "text": "An operator attribution before rejection.", "request_id": "observation-1",
            **changes}


@pytest.mark.parametrize("query", [False, True], ids=["path", "query"])
def test_two_nays_of_three_close_rejected_through_public_route(rejection_case, monkeypatch, query):
    client, config, grants, context = rejection_case
    # Deliberately submit B before A; the independent receipt requires canonical seat order.
    ballots = _votes(client, tuple(reversed(grants[:2])))
    observed = client.post(BASE + "/observations", headers=http.HEADERS, json=_observation(context))
    assert observed.status_code == 200, observed.text
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    response = _close(client, context, query=query)
    assert response.status_code == 200, response.text
    result = response.json()
    expected = _expected_metadata(ballots)
    assert result["context_digest"] == _expected_context()
    assert result["status"] == result["outcome"] == "REJECTED"
    assert result["rejection"] == {"receipt_digest": expected["decision_receipt_digest"]}
    assert result["decree"] is None and result["authority_effect"] == "None"
    assert result["observation_history"] == observed.json()["observation_history"]
    assert result["observations"] == observed.json()["observations"]
    assert json.loads(_row(config.database_path)["finalization_request_json"]) == expected
    before = _snapshot(config.database_path)
    assert _read(http.client_for(config)) == result
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("choices", [("AYE", "NAY"), ("ABSTAIN", "ABSTAIN"), ("NAY", "ABSTAIN")])
def test_ties_and_abstentions_with_quorum_close_as_rejected(rejection_case, choices):
    client, _, grants, context = rejection_case
    _votes(client, grants, choices)
    response = _close(client, context)
    assert response.status_code == 200, response.text
    assert response.json()["status"] == response.json()["outcome"] == "REJECTED"


@pytest.mark.parametrize("choices,outcome", [(("NAY",), "NO_QUORUM"),
                                             (("AYE", "AYE"), "SUPPORTED_PROPOSAL")])
def test_only_rejected_outcome_can_close_without_writes(rejection_case, choices, outcome):
    client, config, grants, context = rejection_case
    _votes(client, grants, choices)
    assert _read(client)["outcome"] == outcome
    before = _snapshot(config.database_path)
    _refusal(_close(client, context), "REJECTED_PROPOSAL_REQUIRED")
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("changes,code", [
    ({"motion_text": MOTION + " "}, "MOTION_CONTENT_MISMATCH"),
    ({"context_digest": "0" * 64}, "DECISION_CONTEXT_MISMATCH"),
])
def test_first_close_requires_exact_motion_and_context(rejection_case, changes, code):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    before = _snapshot(config.database_path)
    _refusal(_close(client, context, **changes), code)
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("grant_state", ["revoked", "expired"])
def test_first_close_rechecks_current_grants_without_writes(rejection_case, grant_state):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    clock = (lambda: http.NOW + timedelta(hours=2)) if grant_state == "expired" else (lambda: http.NOW)
    auth = ConfiguredVoteAuthenticator(grants, clock=clock)
    if grant_state == "revoked":
        auth.revoke(grants[0].grant_id)
    restarted = http.client_for(replace(config, authenticator=auth))
    before = _snapshot(config.database_path)
    code = "VOTE_GRANT_EXPIRED" if grant_state == "expired" else "VOTE_GRANT_REFUSED"
    _refusal(_close(restarted, context), code, 403)
    assert _snapshot(config.database_path) == before


def test_first_close_reauthenticates_persisted_ballot_proof(rejection_case):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    decision = json.loads(_row(config.database_path)["decision_json"])
    decision["ballots"][0]["signature"] = "0" * 64
    _change_row(config.database_path, decision_json=json.dumps(decision))
    before = _snapshot(config.database_path)
    _refusal(_close(client, context), "VOTE_AUTHENTICATION_FAILED", 403)
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("grant_state", ["revoked", "expired"])
def test_terminal_retry_is_historical_without_authentication_or_writes(rejection_case, monkeypatch,
                                                                      grant_state):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    first = _close(client, context)
    assert first.status_code == 200, first.text
    clock = (lambda: http.NOW + timedelta(hours=2)) if grant_state == "expired" else (lambda: http.NOW)
    auth = ConfiguredVoteAuthenticator(grants, clock=clock)
    if grant_state == "revoked":
        auth.revoke(grants[0].grant_id)
    monkeypatch.setattr(auth, "verify", _forbidden)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    restarted = http.client_for(replace(config, authenticator=auth))
    before = _snapshot(config.database_path)
    retry = _close(restarted, context, query=True)
    assert retry.status_code == 200 and retry.json() == first.json()
    assert _read(restarted) == first.json()
    _refusal(restarted.post(BASE + "/verification", headers=http.HEADERS,
                            json={"context_digest": context.digest.value}),
             "FINALIZED_PROPOSAL_REQUIRED")
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("changes,code", [
    ({"motion_text": MOTION + " "}, "FINALIZATION_REQUEST_CONFLICT"),
    ({"context_digest": "0" * 64}, "FINALIZATION_REQUEST_CONFLICT"),
    ({"request_id": "different-request"}, "SESSION_CLOSED"),
])
def test_rejected_terminal_key_cannot_rebind_content(rejection_case, changes, code):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    assert _close(client, context).status_code == 200
    before = _snapshot(config.database_path)
    _refusal(_close(http.client_for(config), context, **changes), code)
    assert _snapshot(config.database_path) == before


def test_rejected_session_blocks_new_votes_observations_approval_and_veto(rejection_case):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    observation = _observation(context)
    assert client.post(BASE + "/observations", headers=http.HEADERS, json=observation).status_code == 200
    closed = _close(client, context)
    assert closed.status_code == 200
    before = _snapshot(config.database_path)
    _refusal(client.post(BASE + "/votes", headers=http.HEADERS,
                         json={"ballots": [http.ballot(grants[2], "NAY")]}), "SESSION_CLOSED")
    _refusal(client.post(BASE + "/observations", headers=http.HEADERS,
                         json=_observation(context, request_id="fresh")), "SESSION_CLOSED")
    for key in ("reject-once", "approval-once", None):
        _refusal(client.post(BASE + "/decision", headers=http.HEADERS,
                             json={"motion_text": MOTION, "request_id": key}), "SESSION_CLOSED")
    replay = client.post(BASE + "/observations", headers=http.HEADERS, json=observation)
    assert replay.status_code == 200 and replay.json() == closed.json()
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        workflow = CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow, authenticator=config.authenticator)
        with pytest.raises(DomainInvariantError) as error:
            workflow.veto_session(SID, "Cannot replace recorded rejection")
        assert error.value.code == "SESSION_CLOSED"
    finally:
        uow.close()
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("motion,status", [(MOTION, "RESOLVED"), ("This result is flawless.", "VETOED")])
def test_approval_or_audit_veto_cannot_replay_as_rejection(tmp_path, motion, status):
    client, config, grants, context = _host(tmp_path / "other-operation.sqlite", motion=motion)
    _votes(client, grants, ("AYE", "AYE"))
    response = client.post(BASE + "/decision", headers=http.HEADERS,
                           json={"motion_text": motion, "request_id": "reject-once"})
    assert response.status_code == (200 if status == "RESOLVED" else 409), response.text
    assert _read(client)["status"] == status
    before = _snapshot(config.database_path)
    _refusal(_close(client, context, motion_text=motion), "SESSION_CLOSED")
    assert _snapshot(config.database_path) == before


def test_failure_after_sql_write_rolls_back_rejection_and_key(rejection_case, monkeypatch):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    before = _snapshot(config.database_path)
    save = SqliteSessionStore.save

    def fail_after_save(store, session):
        save(store, session)
        raise DomainInvariantError("INJECTED_WRITE_FAILURE")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fail_after_save)
        _refusal(_close(client, context), "INJECTED_WRITE_FAILURE")
    assert _snapshot(config.database_path) == before
    assert _close(client, context).status_code == 200


@pytest.mark.parametrize("query", [False, True])
@pytest.mark.parametrize("headers,status,code", [
    ({}, 401, "OPERATOR_CREDENTIAL_REQUIRED"),
    ({"Authorization": "Bearer wrong"}, 403, "OPERATOR_CREDENTIAL_REFUSED"),
])
def test_rejection_authentication_precedes_parse_and_storage(rejection_case, monkeypatch,
                                                            query, headers, status, code):
    client, config, _, _ = rejection_case
    before = _snapshot(config.database_path)
    monkeypatch.setattr(api, "SqliteGovernanceUnitOfWork", _forbidden)
    url = "/api/councils/meetings/rejection" if query else BASE + "/rejection"
    response = client.post(url, params={"session_id": SID} if query else None,
                           headers=headers, content=b"{malformed")
    _refusal(response, code, status)
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("mutation", ["missing-key", "claimed-outcome"])
def test_rejection_requires_key_and_refuses_caller_outcome(rejection_case, mutation):
    client, config, _, context = rejection_case
    body = _body(context)
    if mutation == "missing-key":
        del body["request_id"]
    else:
        body["outcome"] = "REJECTED"
    before = _snapshot(config.database_path)
    _refusal(client.post(BASE + "/rejection", headers=http.HEADERS, json=body),
             "INVALID_DECISION_REQUEST", 422)
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("mutation", [
    "missing", "wrong-command", "wrong-receipt", "unknown-kind", "approval-record",
    "duplicate-key", "extra-key", "boolean-key", "active-state", "veto-reason", "ballot-proof",
])
def test_corrupt_rejection_envelopes_refuse_get_and_retry_without_writes(rejection_case, mutation):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    assert _close(client, context).status_code == 200
    raw = _row(config.database_path)["finalization_request_json"]
    record = json.loads(raw)
    if mutation == "ballot-proof":
        decision = json.loads(_row(config.database_path)["decision_json"])
        decision["ballots"][0]["signature"] = "0" * 64
        changes = {"decision_json": json.dumps(decision)}
    else:
        changes = _corruption(mutation, record, raw)
    _change_row(config.database_path, **changes)
    before = _snapshot(config.database_path)
    _refusal(client.get(BASE + "/decision", headers=http.HEADERS),
             "INVALID_STORED_FINALIZATION_REQUEST", 500)
    _refusal(_close(client, context), "INVALID_STORED_FINALIZATION_REQUEST", 500)
    assert _snapshot(config.database_path) == before


def _corruption(mutation, record, raw):
    scalars = {"missing": {"finalization_request_json": None},
               "active-state": {"status": "DELIBERATING"},
               "veto-reason": {"blackrod_veto_reason": "Contradictory veto"},
               "duplicate-key": {"finalization_request_json": raw[:-1] + ',"kind":"CLOSE_REJECTED"}'}}
    if mutation in scalars:
        return scalars[mutation]
    edits = {"wrong-command": {"command_digest": "0" * 64},
             "wrong-receipt": {"decision_receipt_digest": "0" * 64},
             "unknown-kind": {"kind": "RATIFY"}, "extra-key": {"untrusted": True},
             "boolean-key": {"request_id": True}}
    if mutation == "approval-record":
        record = {"schema": "oegov-finalization-request-v1", "request_id": record["request_id"],
                  "command_digest": record["command_digest"]}
    else:
        record = {**record, **edits[mutation]}
    return {"finalization_request_json": json.dumps(record)}


def test_valid_rejection_metadata_cannot_be_transplanted_between_sessions(rejection_case):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    assert _close(client, context).status_code == 200
    donor, _, donor_grants, donor_context = _host(config.database_path, sid="donor-session")
    _votes(donor, donor_grants, sid="donor-session")
    assert _close(donor, donor_context, sid="donor-session").status_code == 200
    valid_donor = _row(config.database_path, "donor-session")["finalization_request_json"]
    _change_row(config.database_path, finalization_request_json=valid_donor)
    before = _snapshot(config.database_path)
    _refusal(_close(client, context), "INVALID_STORED_FINALIZATION_REQUEST", 500)
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("operation", ["woland_interjects", "yeshua_proclaims", "god_speaks",
                                        "anomalon_sends_postcard", "apply_blackrod_veto",
                                        "ratify_resolution", "close_rejected_proposal"])
def test_raw_string_rejected_status_cannot_bypass_direct_terminal_guards(rejection_case, operation):
    client, config, grants, context = rejection_case
    _votes(client, grants)
    assert _close(client, context).status_code == 200
    before = _snapshot(config.database_path)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        session = SqliteSessionStore(uow).get(SID)
        session.status = "REJECTED"
        with pytest.raises(DomainInvariantError) as error:
            getattr(session, operation)("No replacement")
        assert error.value.code == "SESSION_CLOSED"
        assert session.status == "REJECTED"
    finally:
        uow.close()
    assert _snapshot(config.database_path) == before
