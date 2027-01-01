"""Public creation from a trusted roster, durable exact motion. AuthorityEffect: None."""

import json
import sqlite3
from dataclasses import replace
from datetime import timedelta
from fractions import Fraction

import pytest
from fastapi.testclient import TestClient

from omega_engine_governance.domain.council_deliberation.council_profile import CouncilProfile
from omega_engine_governance.domain.council_deliberation.decision import CouncilSeat
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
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
from omega_engine_governance.tests.integration import test_council_decision_http as decision_http
from omega_engine_governance.tests.integration.test_council_decision_http import (
    HEADERS,
    NOW,
    TOKEN,
    ballot,
    client_for,
    digest,
)

configured = decision_http.configured
PREFIX = "/api/councils/meetings"
MOTION = "  Consider a bounded proposal.\r\nRetain exact café / cafe\u0301 bytes.\n"


@pytest.fixture
def start_host(tmp_path):
    profile = CouncilProfile("techne-standard", "LogosTechne", "roster-1",
                             (CouncilSeat("A", Fraction(1)),), digest("contract"))
    command = {
        "profile_id": profile.profile_id, "profile_digest": profile.digest.value,
        "session_id": "created/session", "topic": "Motion title",
        "motion_id": "motion-1", "motion_revision": 1, "motion_text": MOTION,
        "evidence_digest": digest("supplied-evidence-reference").value,
    }
    context = profile.context_for(command["motion_id"], 1, MOTION,
                                  digest("supplied-evidence-reference"))
    grant = SeatGrant("grant-A", "principal-A", "A", command["session_id"], context.digest,
                      NOW + timedelta(hours=1), b"test-only-key-for-new-session-12345")
    auth = ConfiguredVoteAuthenticator((grant,), clock=lambda: NOW)
    path = tmp_path / "start.sqlite"
    uow = SqliteGovernanceUnitOfWork(str(path))
    try:
        with uow:
            pass
    finally:
        uow.close()
    config = DecisionApiConfig(path, TOKEN, auth, (profile,))
    return client_for(config), config, command, grant


def create(client, command):
    return client.post(PREFIX + "/configured", headers=HEADERS, json=command)


def read(client, command):
    return client.get(PREFIX + "/decision", params={"session_id": command["session_id"]},
                      headers=HEADERS)


def test_configured_creation_is_public_and_fail_closed_without_profiles(configured):
    client, _, _ = configured
    result = create(client, {
        "profile_id": "unknown", "profile_digest": "a" * 64, "session_id": "new",
        "topic": "Title", "motion_id": "motion-new", "motion_revision": 1,
        "motion_text": "A proposal.", "evidence_digest": "b" * 64,
    })
    assert result.status_code == 409
    assert result.json()["detail"]["code"] == "COUNCIL_PROFILE_NOT_FOUND"


def test_public_start_reopen_vote_finalize_without_advisory_provider(start_host, monkeypatch):
    _, config, command, grant = start_host
    from omega_engine_governance.frontend.api import main

    monkeypatch.setattr(main.app.state, "council_decision_config", config, raising=False)
    client = TestClient(main.app)
    catalog = client.get(PREFIX + "/profiles", headers=HEADERS)
    assert catalog.status_code == 200
    assert catalog.json()["profiles"] == [{**config.profiles[0].to_payload(),
                                           "profile_digest": command["profile_digest"]}]
    response = create(client, command)
    assert response.status_code == 201, response.text
    assert response.headers["cache-control"] == "no-store"
    record = response.json()
    assert record["motion_text"] == MOTION
    assert record["context"]["motion_digest"] == digest(MOTION).value
    assert record["context_digest"] == grant.context_digest.value
    assert record["ballots"] == [] and record["outcome"] == "NO_QUORUM"
    assert record["authority_effect"] == "None"
    restarted = client_for(replace(config, authenticator=ConfiguredVoteAuthenticator(
        (grant,), clock=lambda: NOW)))
    assert read(restarted, command).json() == record
    params = {"session_id": command["session_id"]}
    vote = restarted.post(PREFIX + "/votes", params=params, headers=HEADERS,
                           json={"ballots": [ballot(grant)]})
    assert vote.status_code == 200, vote.text
    final = restarted.post(PREFIX + "/decision", params=params, headers=HEADERS,
                            json={"motion_text": MOTION})
    assert final.status_code == 200, final.text
    assert final.json()["decree"]["text"] == MOTION
    assert read(client_for(config), command).json() == final.json()
    assert create(client, command).status_code == 409
    assert read(client, command).json() == final.json()


@pytest.mark.parametrize("method,path", [("get", "/profiles"), ("post", "/configured")])
@pytest.mark.parametrize("headers,status", [({}, 401), ({"Authorization": "Bearer bad"}, 403)])
def test_authentication_precedes_parse_or_storage(start_host, monkeypatch, method, path,
                                                headers, status):
    client, _, _, _ = start_host
    from omega_engine_governance.frontend.api import council_decisions

    monkeypatch.setattr(council_decisions, "SqliteGovernanceUnitOfWork",
                        lambda *_: pytest.fail("Unauthorized storage access"))
    result = client.request(method, PREFIX + path, headers=headers, content="invalid secret")
    assert result.status_code == status
    assert result.headers["cache-control"] == "no-store"
    assert "secret" not in result.text


@pytest.mark.parametrize("field,value", [
    ("seats", []), ("policy_id", "another-policy"), ("contract_digest", "f" * 64),
    ("grants", []), ("passed", True), ("motion_revision", True),
    ("motion_revision", 0), ("evidence_digest", "not-a-digest"),
])
def test_client_cannot_supply_trust_configuration_or_invalid_motion_revision(start_host,
                                                                          field, value):
    client, _, command, _ = start_host
    assert create(client, {**command, field: value}).status_code == 422
    assert read(client, command).status_code == 404


@pytest.mark.parametrize("text", [" \t\r\n", "x" * 65537, "\ud800"],
                         ids=["blank", "oversized", "invalid-unicode"])
def test_invalid_text_never_creates_a_session(start_host, text):
    client, _, command, _ = start_host
    # ASCII JSON permits exercising a lone surrogate through the actual request decoder.
    result = client.post(PREFIX + "/configured", headers={**HEADERS, "Content-Type": "application/json"},
                         content=json.dumps({**command, "motion_text": text}))
    assert result.status_code in (409, 422)
    assert read(client, command).status_code == 404


@pytest.mark.parametrize("title", [" \t", "\ud800"], ids=["blank", "invalid-unicode"])
def test_invalid_title_is_a_sanitized_request_refusal(start_host, title):
    client, _, command, _ = start_host
    result = client.post(PREFIX + "/configured", headers={**HEADERS, "Content-Type": "application/json"},
                         content=json.dumps({**command, "topic": title}))
    assert result.status_code == 422
    assert result.json() == {"detail": {"code": "INVALID_DECISION_REQUEST"}}
    assert read(client, command).status_code == 404


def test_profile_change_refuses_stale_request_and_preserves_existing_snapshot(start_host):
    client, config, command, _ = start_host
    assert create(client, command).status_code == 201
    before = read(client, command).json()
    changed = replace(config.profiles[0], seats=(CouncilSeat("new-seat", Fraction(2)),),
                      roster_revision="roster-2")
    restarted = client_for(replace(config, profiles=(changed,)))
    stale = create(restarted, {**command, "session_id": "second"})
    assert stale.status_code == 409
    assert stale.json()["detail"]["code"] == "COUNCIL_PROFILE_CHANGED"
    assert read(restarted, {"session_id": "second"}).status_code == 404
    assert read(restarted, command).json() == before


def test_duplicate_session_never_replaces_existing_motion(start_host):
    client, _, command, _ = start_host
    assert create(client, command).status_code == 201
    before = read(client, command).json()
    result = create(client, {**command, "motion_text": "Changed motion"})
    assert result.status_code == 409
    assert result.json()["detail"]["code"] == "SESSION_ALREADY_EXISTS"
    assert read(client, command).json() == before


def test_new_session_cannot_reuse_other_context_grants(start_host):
    client, _, command, grant = start_host
    other = {**command, "session_id": "unprovisioned", "motion_text": "Different motion"}
    response = create(client, other)
    assert response.status_code == 201
    result = client.post(PREFIX + "/votes", params={"session_id": other["session_id"]},
                         headers=HEADERS, json={"ballots": [ballot(
                             grant, session_id=other["session_id"],
                             context_digest=response.json()["context_digest"])]})
    assert result.status_code == 403
    assert result.json()["detail"]["code"] == "VOTE_GRANT_SCOPE_MISMATCH"
    assert read(client, other).json()["ballots"] == []


@pytest.mark.parametrize("stored_text", ["Changed text", "", b"not text"])
def test_corrupt_stored_motion_fails_closed(start_host, stored_text):
    client, config, command, _ = start_host
    assert create(client, command).status_code == 201
    with sqlite3.connect(config.database_path) as conn:
        conn.execute("UPDATE council_sessions SET motion_text=? WHERE session_id=?",
                     (stored_text, command["session_id"]))
    result = read(client, command)
    assert result.status_code == 500
    assert result.json() == {"detail": {"code": "INVALID_STORED_MOTION"}}
    assert result.headers["cache-control"] == "no-store"


def test_invalid_in_memory_motion_is_refused_before_saving(start_host):
    client, config, command, _ = start_host
    assert create(client, command).status_code == 201
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        session = store.get(command["session_id"])
        session.motion_text = "Replaced after creation"
        with pytest.raises(DomainInvariantError, match="MOTION_CONTENT_MISMATCH"), uow:
            store.save(session)
    finally:
        uow.close()
    assert read(client, command).json()["motion_text"] == MOTION


def test_additive_migration_keeps_legacy_motion_unknown(configured):
    client, config, _ = configured
    before = decision_http.read(client)
    with sqlite3.connect(config.database_path) as conn:
        conn.execute("ALTER TABLE council_sessions DROP COLUMN motion_text")
    after = decision_http.read(client_for(config))
    assert after == before
    assert after["motion_text"] is None


def test_catalog_requires_immutable_unique_valid_profiles(start_host):
    _, config, _, _ = start_host
    profile = config.profiles[0]
    for profiles in ([profile], (profile, profile), ("untrusted",)):
        with pytest.raises(ValueError):
            replace(config, profiles=profiles)
    with pytest.raises(DomainInvariantError, match="UNSUPPORTED_DECISION_POLICY"):
        replace(profile, policy_id="authority")
    with pytest.raises(DomainInvariantError, match="DUPLICATE_SEAT"):
        replace(profile, seats=profile.seats * 2)
