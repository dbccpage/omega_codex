"""Production SQLite observation continuity controls. AuthorityEffect: None."""

import json
import sqlite3
from copy import deepcopy

import pytest
from fastapi.testclient import TestClient

from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import test_council_decision_http as decision_http
from omega_engine_governance.tests.integration.test_council_decision_http import (
    BASE,
    HEADERS,
    MOTION,
    SID,
    ballot,
    client_for,
    read,
)
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

FIELDS = ("woland_interjections", "yeshua_proclamations", "divine_revelations", "anomalon_postcards")
configured = decision_http.configured


def test_all_existing_observation_fields_survive_sqlite_reopen(tmp_path):
    path = tmp_path / "observations.sqlite"
    uow = SqliteGovernanceUnitOfWork(str(path))
    try:
        store = SqliteSessionStore(uow)
        session = CouncilDeliberationWorkflow(store, uow).convene_session(
            "LogosTechne", "Recorded observations", "observations-one"
        )
        session.woland_interjects("First challenge: café", "A minority objection")
        session.woland_interjects("Second challenge", "Order must survive")
        session.yeshua_proclaims("An attributed ethical concern")
        session.god_speaks("An explicitly supplied attribution")
        session.anomalon_sends_postcard("A bounded observation", "Boundary A")
        expected = {name: deepcopy(getattr(session, name)) for name in FIELDS}
        with uow:
            store.save(session)
    finally:
        uow.close()
    reopened = SqliteGovernanceUnitOfWork(str(path))
    try:
        restored = SqliteSessionStore(reopened).get("observations-one")
        assert {name: getattr(restored, name) for name in FIELDS} == expected
    finally:
        reopened.close()


def observation(client, kind="woland_interjection", **fields):
    return {"kind": kind, "context_digest": read(client)["context_digest"],
            "text": "An operator-supplied objection", **fields}


def test_http_records_all_kinds_and_reopens_without_changing_decision(configured, monkeypatch):
    _, config, grants = configured
    from omega_engine_governance.frontend.api import main

    monkeypatch.setattr(main.app.state, "council_decision_config", config, raising=False)
    client = TestClient(main.app)
    assert client.post(BASE + "/votes", headers=HEADERS,
                       json={"ballots": [ballot(g) for g in grants[:2]]}).status_code == 200
    before = read(client)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        receipt_before = SqliteSessionStore(uow).get(SID).decision.receipt_digest(SID).value
    finally:
        uow.close()
    bodies = [
        observation(client, text="First challenge: café", satire_notes="Preserved dissent"),
        observation(client, text="Second challenge", satire_notes="Still in order"),
        observation(client, "yeshua_proclamation", text="An attributed ethical concern"),
        observation(client, "divine_revelation", text="Explicit supplied text"),
        observation(client, "anomalon_postcard", text="<script>literal()</script>",
                    coordinates="Boundary A"),
    ]
    for body in bodies:
        response = client.post("/api/councils/meetings/observations", params={"session_id": SID},
                               headers=HEADERS, json=body)
        assert response.status_code == 200, response.text
    expected = {
        "woland_interjections": [
            {"proposition": "First challenge: café", "satire_notes": "Preserved dissent",
             "speaker": "Woland & Retinue", "authority_effect": "None"},
            {"proposition": "Second challenge", "satire_notes": "Still in order",
             "speaker": "Woland & Retinue", "authority_effect": "None"},
        ],
        "yeshua_proclamations": ["An attributed ethical concern"],
        "divine_revelations": ["Explicit supplied text"],
        "anomalon_postcards": [{"text": "<script>literal()</script>", "coordinates": "Boundary A",
                                "emitter": "Λ_Ω (The Anomalon)", "authority_effect": "None"}],
    }
    restored = read(client_for(config))
    assert restored["observations"] == expected
    for field in ("context", "context_digest", "ballots", "outcome", "decree", "authority_effect"):
        assert restored[field] == before[field]
    response = client.post(BASE + "/decision", headers=HEADERS, json={"motion_text": MOTION})
    assert response.status_code == 200
    assert response.json()["decree"]["receipt_digest"] == receipt_before
    assert read(client_for(config))["observations"] == expected


@pytest.mark.parametrize("headers,status", [({}, 401), ({"Authorization": "Bearer wrong"}, 403)])
@pytest.mark.parametrize("query", [False, True])
def test_observation_authentication_precedes_mutation(configured, headers, status, query):
    client, _, _ = configured
    before = read(client)
    url = f"/api/councils/meetings/observations?session_id={SID}" if query else BASE + "/observations"
    response = client.post(url, headers=headers, json=observation(client))
    assert response.status_code == status
    assert read(client) == before


@pytest.mark.parametrize("changes,status", [
    ({"text": None}, 422), ({"text": True}, 422), ({"text": ""}, 422),
    ({"text": "   "}, 409), ({"text": "\ud800"}, 422),
    ({"speaker": "someone"}, 422), ({"authority_effect": "Granted"}, 422),
    ({"kind": "unknown"}, 422), ({"kind": "divine_revelation", "satire_notes": "extra"}, 422),
    ({"context_digest": "f" * 64}, 409),
])
def test_invalid_or_transplanted_observation_does_not_write(configured, changes, status):
    client, _, _ = configured
    before = read(client)
    body = observation(client, **changes)
    response = client.post(BASE + "/observations",
                           headers={**HEADERS, "Content-Type": "application/json"},
                           content=json.dumps(body))
    assert response.status_code == status
    assert read(client) == before


@pytest.mark.parametrize("terminal", ["resolved", "vetoed"])
def test_terminal_sessions_refuse_observations(configured, terminal):
    client, config, grants = configured
    body = observation(client)
    if terminal == "resolved":
        client.post(BASE + "/votes", headers=HEADERS,
                    json={"ballots": [ballot(g) for g in grants[:2]]})
        assert client.post(BASE + "/decision", headers=HEADERS,
                           json={"motion_text": MOTION}).status_code == 200
    else:
        uow = SqliteGovernanceUnitOfWork(str(config.database_path))
        try:
            CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow).veto_session(SID, "Closed")
        finally:
            uow.close()
    before = read(client)
    response = client.post(BASE + "/observations", headers=HEADERS, json=body)
    assert response.status_code == 409
    assert response.json()["detail"]["code"] == "SESSION_CLOSED"
    assert read(client) == before


def test_advisory_session_refuses_before_saving(configured):
    client, config, _ = configured
    body = observation(client)
    response = client.post("/api/councils/meetings/legacy-session/observations", headers=HEADERS,
                           json=body)
    assert response.status_code == 409
    assert response.json()["detail"]["code"] == "DECISION_CONTEXT_REQUIRED"
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        stored = SqliteSessionStore(uow).get("legacy-session")
        assert stored.status.value == "CONVENED"
        assert all(getattr(stored, field) == [] for field in FIELDS)
    finally:
        uow.close()


def test_partial_write_is_rolled_back(configured, monkeypatch):
    client, _, _ = configured
    before = read(client)
    body = observation(client)
    original = SqliteSessionStore.save

    def fail_after_write(self, session):
        original(self, session)
        raise DomainInvariantError("INJECTED_SAVE_FAILURE")

    monkeypatch.setattr(SqliteSessionStore, "save", fail_after_write)
    response = client.post(BASE + "/observations", headers=HEADERS, json=body)
    assert response.status_code == 409
    assert read(client) == before


@pytest.mark.parametrize("corruption", ["json", "missing", "list", "authority", "session", "context"])
def test_malformed_observation_storage_is_not_silently_cleared(configured, corruption):
    client, config, _ = configured
    assert client.post(BASE + "/observations", headers=HEADERS,
                       json=observation(client)).status_code == 200
    with sqlite3.connect(config.database_path) as connection:
        raw = connection.execute("SELECT observations_json FROM council_sessions WHERE session_id=?",
                                 (SID,)).fetchone()[0]
        payload = json.loads(raw)
        if corruption == "missing":
            del payload["records"]["divine_revelations"]
        elif corruption == "list":
            payload["records"]["yeshua_proclamations"] = [True]
        elif corruption == "authority":
            payload["records"]["woland_interjections"][0]["authority_effect"] = "Granted"
        elif corruption == "session":
            payload["session_id"] = "another-session"
        elif corruption == "context":
            payload["context_digest"] = "f" * 64
        damaged = "{" if corruption == "json" else json.dumps(payload)
        connection.execute("UPDATE council_sessions SET observations_json=? WHERE session_id=?",
                           (damaged, SID))
    response = client.get(BASE + "/decision", headers=HEADERS)
    assert response.status_code == 500
    assert response.json() == {"detail": {"code": "INVALID_STORED_OBSERVATIONS"}}


def test_legacy_database_migration_preserves_session_fields(tmp_path):
    path = tmp_path / "legacy.sqlite"
    with sqlite3.connect(path) as connection:
        connection.execute("""CREATE TABLE council_sessions (
            session_id TEXT PRIMARY KEY, council_name TEXT NOT NULL, topic TEXT NOT NULL,
            status TEXT NOT NULL, votes_json TEXT NOT NULL, decree_json TEXT,
            blackrod_veto_reason TEXT, version INTEGER NOT NULL,
            created_at TEXT NOT NULL, updated_at TEXT NOT NULL, decision_json TEXT)""")
        connection.execute("""INSERT INTO council_sessions VALUES
            ('old', 'Council', 'Historical title', 'DELIBERATING', '{"A":false}', NULL,
             NULL, 1, '2026-01-01', '2026-01-01', NULL)""")
    uow = SqliteGovernanceUnitOfWork(str(path))
    try:
        store = SqliteSessionStore(uow)
        session = store.get("old")
        assert session.topic == "Historical title"
        assert session.votes == {"A": False}
        assert session.status.value == "DELIBERATING"
        assert all(getattr(session, field) == [] for field in FIELDS)
        session.woland_interjects("New observation after migration")
        with uow:
            store.save(session)
        assert store.get("old").woland_interjections == session.woland_interjections
    finally:
        uow.close()
