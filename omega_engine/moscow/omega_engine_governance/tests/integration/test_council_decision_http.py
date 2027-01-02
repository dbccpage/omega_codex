"""Real SQLite and signed-ballot HTTP controls. AuthorityEffect: None."""

import hashlib
import hmac
import json
import sqlite3
from dataclasses import replace
from datetime import datetime, timedelta, timezone
from fractions import Fraction
from urllib.parse import quote

import pytest
from fastapi import FastAPI
from fastapi.testclient import TestClient

from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilSeat,
    DecisionContext,
    SeatRole,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.frontend.api.council_decisions import DecisionApiConfig, router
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
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

SID = "http-decision"
BASE = f"/api/councils/meetings/{SID}"
TOKEN = "test-only-operator-token-0123456789"
HEADERS = {"Authorization": f"Bearer {TOKEN}"}
NOW = datetime(2026, 10, 11, tzinfo=timezone.utc)
MOTION = "Supports a bounded proposal under stated assumptions."


def digest(text):
    return Digest.sha256(hashlib.sha256(text.encode()).hexdigest())


def client_for(config=None):
    app = FastAPI()
    app.include_router(router)
    if config is not None:
        app.state.council_decision_config = config
    return TestClient(app)


@pytest.fixture
def configured(tmp_path):
    context = DecisionContext(
        council_id="LogosTechne", roster_revision="roster-1",
        seats=(CouncilSeat("A", Fraction(1)), CouncilSeat("B", Fraction(1)),
               CouncilSeat("observer", Fraction(0), SeatRole.OBSERVER)),
        motion_id="motion-1", motion_revision=1, motion_digest=digest(MOTION),
        evidence_digest=digest("evidence"), contract_digest=digest("contract"),
        policy_id="standard-proposal-v1",
    )
    grants = tuple(
        SeatGrant(f"grant-{seat}", f"principal-{seat}", seat, SID, context.digest,
                  NOW + timedelta(hours=1), hashlib.sha256(f"test-key-{seat}".encode()).digest())
        for seat in ("A", "B", "observer", "foreign")
    )
    auth = ConfiguredVoteAuthenticator(grants, clock=lambda: NOW)
    path = tmp_path / "decisions.sqlite"
    uow = SqliteGovernanceUnitOfWork(str(path))
    try:
        workflow = CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow, authenticator=auth)
        workflow.convene_session("LogosTechne", "A title distinct from the exact motion", SID,
                                 context=context)
        workflow.convene_session("LogosTechne", "Advisory", "legacy-session")
    finally:
        uow.close()
    config = DecisionApiConfig(path, TOKEN, auth)
    return client_for(config), config, grants


def ballot(grant, choice="AYE", **changes):
    # Independent wire encoder; do not call the production signing helper.
    wire = {
        "session_id": grant.session_id, "context_digest": grant.context_digest.value,
        "principal_id": grant.principal_id, "seat_id": grant.seat_id,
        "grant_id": grant.grant_id, "choice": choice,
    }
    wire.update(changes)
    signing = {"scheme": "oegov-ballot-hmac-sha256-v1", **wire}
    raw = json.dumps(signing, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    return {**wire, "signature": hmac.digest(grant.key, raw, "sha256").hex()}


def read(client):
    response = client.get(BASE + "/decision", headers=HEADERS)
    assert response.status_code == 200, response.text
    return response.json()


def test_real_app_mount_is_fail_closed_without_configuration(monkeypatch):
    from omega_engine_governance.frontend.api import main

    monkeypatch.delattr(main.app.state, "council_decision_config", raising=False)
    response = TestClient(main.app).get(BASE + "/decision")
    assert response.status_code == 503
    assert response.json() == {"detail": {"code": "DECISION_API_UNCONFIGURED"}}


@pytest.mark.parametrize("method,suffix", [("get", "/decision"), ("post", "/votes"),
                                         ("post", "/decision")])
@pytest.mark.parametrize("headers,status", [({}, 401), ({"Authorization": "Bearer wrong"}, 403)])
def test_operator_auth_before_parsing_or_database_access(configured, monkeypatch, method,
                                                       suffix, headers, status):
    client, _, _ = configured
    from omega_engine_governance.frontend.api import council_decisions

    def forbidden(*args, **kwargs):
        pytest.fail("Unauthorized request opened storage")

    monkeypatch.setattr(council_decisions, "SqliteGovernanceUnitOfWork", forbidden)
    response = client.request(method, BASE + suffix, headers=headers, content="malformed secret")
    assert response.status_code == status
    assert "secret" not in response.text
    assert response.headers["cache-control"] == "no-store"


def test_vote_finalize_and_reopen_with_new_app(configured, monkeypatch):
    client, config, grants = configured
    from omega_engine_governance.frontend.api import main

    monkeypatch.setattr(main.app.state, "council_decision_config", config, raising=False)
    client = TestClient(main.app)
    before = read(client)
    assert before["outcome"] == "NO_QUORUM"
    assert before["ballots"] == []
    response = client.post(BASE + "/votes", headers=HEADERS,
                           json={"ballots": [ballot(g) for g in grants[:2]]})
    assert response.status_code == 200, response.text
    assert response.json()["outcome"] == "SUPPORTED_PROPOSAL"
    assert response.json()["decree"] is None
    response = client.post(BASE + "/decision", headers=HEADERS, json={"motion_text": MOTION})
    assert response.status_code == 200, response.text
    final = response.json()
    assert final["decree"]["text"] == MOTION
    assert len(final["decree"]["receipt_digest"]) == 64
    assert final["authority_effect"] == "None"
    # New app, verifier and connections, reading the same durable file.
    restarted = client_for(DecisionApiConfig(config.database_path, TOKEN,
                          ConfiguredVoteAuthenticator(grants, clock=lambda: NOW)))
    assert read(restarted) == final
    assert TOKEN not in response.text and "signature" not in response.text
    for suffix, body in [("/votes", {"ballots": [ballot(grants[0])]}),
                         ("/decision", {"motion_text": MOTION})]:
        refused = restarted.post(BASE + suffix, headers=HEADERS, json=body)
        assert refused.status_code == 409
        assert refused.json()["detail"]["code"] == "SESSION_CLOSED"
    assert read(restarted) == final


@pytest.mark.parametrize("attack", ["forged", "expired", "revoked", "session", "context",
                                   "observer", "foreign", "principal"])
def test_invalid_vote_batch_leaves_no_partial_ballots(configured, attack):
    client, config, grants = configured
    before = read(client)
    bad = ballot(grants[1])
    if attack == "forged":
        bad["signature"] = "0" * 64
    elif attack == "expired":
        expired = ConfiguredVoteAuthenticator(grants, clock=lambda: NOW + timedelta(hours=2))
        client = client_for(DecisionApiConfig(config.database_path, TOKEN, expired))
    elif attack == "revoked":
        config.authenticator.revoke(grants[1].grant_id)
    elif attack in ("observer", "foreign"):
        bad = ballot(grants[2 if attack == "observer" else 3])
    else:
        field = {"session": "session_id", "context": "context_digest",
                 "principal": "principal_id"}[attack]
        bad = ballot(grants[1], **{field: "f" * 64 if attack == "context" else "other"})
    response = client.post(BASE + "/votes", headers=HEADERS,
                           json={"ballots": [ballot(grants[0]), bad]})
    assert response.status_code in (403, 409)
    assert read(client) == before


@pytest.mark.parametrize("attack", ["revoked", "expired", "motion", "negative"])
def test_finalization_uses_stored_votes_and_rechecks_grants(configured, attack):
    client, config, grants = configured
    choice = "NAY" if attack == "negative" else "AYE"
    response = client.post(BASE + "/votes", headers=HEADERS,
                           json={"ballots": [ballot(g, choice) for g in grants[:2]]})
    assert response.status_code == 200
    before = read(client)
    if attack == "revoked":
        config.authenticator.revoke(grants[0].grant_id)
    elif attack == "expired":
        auth = ConfiguredVoteAuthenticator(grants, clock=lambda: NOW + timedelta(hours=2))
        client = client_for(DecisionApiConfig(config.database_path, TOKEN, auth))
    motion = "Changed motion" if attack == "motion" else MOTION
    response = client.post(BASE + "/decision", headers=HEADERS, json={"motion_text": motion})
    assert response.status_code in (403, 409)
    assert read(client) == before


@pytest.mark.parametrize("suffix,body", [
    ("/decision", {"motion_text": MOTION, "passed": True}),
    ("/decision", {"motion_text": True}),
    ("/decision", {"motion_text": MOTION, "key": "secret-input"}),
    ("/votes", {"ballots": []}),
    ("/votes", {"ballots": [], "grants": []}),
])
def test_strict_requests_are_sanitized_and_do_not_write(configured, suffix, body):
    client, _, _ = configured
    before = read(client)
    response = client.post(BASE + suffix, headers=HEADERS, json=body)
    assert response.status_code == 422
    assert response.json() == {"detail": {"code": "INVALID_DECISION_REQUEST"}}
    assert read(client) == before


def test_duplicates_unknown_and_advisory_sessions(configured):
    client, _, grants = configured
    body = {"ballots": [ballot(grants[0])]}
    assert client.post(BASE + "/votes", headers=HEADERS, json=body).status_code == 200
    before = read(client)
    response = client.post(BASE + "/votes", headers=HEADERS, json=body)
    assert response.status_code == 409
    assert response.json()["detail"]["code"] == "DUPLICATE_VOTE"
    assert read(client) == before
    for sid, status in [("unknown", 404), ("legacy-session", 409)]:
        response = client.get(f"/api/councils/meetings/{sid}/decision", headers=HEADERS)
        assert response.status_code == status


def test_storage_errors_hide_details_and_deleted_database_is_not_recreated(configured):
    client, config, _ = configured
    config.database_path.unlink()
    response = client.get(BASE + "/decision", headers=HEADERS)
    assert response.status_code == 503
    assert response.json() == {"detail": {"code": "DECISION_STORAGE_UNAVAILABLE"}}
    assert not config.database_path.exists()


@pytest.mark.parametrize("sid,query_selector", [("session/one", False), (".", True),
                                               ("..", True), ("group/../decision", True),
                                               ("/", True)])
def test_domain_session_ids_can_be_read_voted_and_finalized(configured, sid, query_selector):
    _, config, grants = configured
    scoped_grants = tuple(replace(g, session_id=sid) for g in grants)
    auth = ConfiguredVoteAuthenticator(scoped_grants, clock=lambda: NOW)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        context = store.get(SID).decision.context
        workflow = CouncilDeliberationWorkflow(store, uow, authenticator=auth)
        workflow.convene_session("LogosTechne", "Slash session", sid, context=context)
    finally:
        uow.close()
    client = client_for(DecisionApiConfig(config.database_path, TOKEN, auth))
    base = "/api/councils/meetings"

    def url(action):
        if query_selector:
            return f"{base}/{action}?session_id={quote(sid, safe='')}"
        return f"{base}/{quote(sid, safe='')}/{action}"

    response = client.get(url("decision"), headers=HEADERS)
    assert response.status_code == 200
    assert response.json()["session_id"] == sid
    response = client.post(url("votes"), headers=HEADERS,
                           json={"ballots": [ballot(g) for g in scoped_grants[:2]]})
    assert response.status_code == 200
    response = client.post(url("decision"), headers=HEADERS, json={"motion_text": MOTION})
    assert response.status_code == 200
    assert response.json()["decree"]["text"] == MOTION


@pytest.mark.parametrize("field,value", [("seat_id", True), ("choice", True),
                                        ("signature", "A" * 64), ("key", "secret-input")])
def test_malformed_ballot_wire_is_refused_without_echo_or_mutation(configured, field, value):
    client, _, grants = configured
    before = read(client)
    vote = {**ballot(grants[0]), field: value}
    response = client.post(BASE + "/votes", headers=HEADERS, json={"ballots": [vote]})
    assert response.status_code == 422
    assert response.json() == {"detail": {"code": "INVALID_DECISION_REQUEST"}}
    assert read(client) == before


def test_corrupt_stored_decision_has_safe_error(configured):
    client, config, _ = configured
    with sqlite3.connect(config.database_path) as connection:
        connection.execute("UPDATE council_sessions SET decision_json = ? WHERE session_id = ?",
                           ('{"private-path":"secret"}', SID))
    response = client.get(BASE + "/decision", headers=HEADERS)
    assert response.status_code == 500
    assert response.json() == {"detail": {"code": "INVALID_STORED_DECISION"}}
    assert response.headers["cache-control"] == "no-store"
