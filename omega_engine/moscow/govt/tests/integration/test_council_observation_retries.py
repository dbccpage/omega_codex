"""Durable request-ID controls for observation writes. AuthorityEffect: None."""

import json
import sqlite3
from concurrent.futures import ThreadPoolExecutor
from threading import Barrier, Lock

import pytest

from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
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

configured = decision_http.configured


def command(client, **changes):
    return {"kind": "woland_interjection", "context_digest": read(client)["context_digest"],
            "text": "A retry must not duplicate this objection", "request_id": "request-1",
            **changes}


def test_same_request_replayed_after_reopen_appends_once(configured):
    client, config, _ = configured
    body = command(client)
    first = client.post(BASE + "/observations", headers=HEADERS, json=body)
    assert first.status_code == 200, first.text
    reopened = client_for(config)
    second = reopened.post(BASE + "/observations", headers=HEADERS, json=body)
    assert second.status_code == 200, second.text
    assert second.json() == first.json()
    assert len(read(reopened)["observations"]["woland_interjections"]) == 1


def stored_row(config):
    with sqlite3.connect(config.database_path) as connection:
        return connection.execute("SELECT * FROM council_sessions WHERE session_id=?", (SID,)).fetchone()


@pytest.mark.parametrize("changes,code", [
    ({"text": "Different text"}, "OBSERVATION_REQUEST_CONFLICT"),
    ({"text": " A retry must not duplicate this objection"}, "OBSERVATION_REQUEST_CONFLICT"),
    ({"kind": "divine_revelation"}, "OBSERVATION_REQUEST_CONFLICT"),
    ({"satire_notes": "Different notes"}, "OBSERVATION_REQUEST_CONFLICT"),
    ({"context_digest": "f" * 64}, "OBSERVATION_CONTEXT_MISMATCH"),
])
def test_conflicting_reuse_refuses_without_a_write(configured, changes, code):
    client, config, _ = configured
    body = command(client)
    assert client.post(BASE + "/observations", headers=HEADERS, json=body).status_code == 200
    before = stored_row(config)
    response = client.post(BASE + "/observations", headers=HEADERS, json={**body, **changes})
    assert response.status_code == 409
    assert response.json()["detail"]["code"] == code
    assert stored_row(config) == before


@pytest.mark.parametrize("terminal", ["resolved", "vetoed"])
def test_exact_terminal_retry_returns_current_view_without_saving(configured, monkeypatch, terminal):
    client, config, grants = configured
    body = command(client)
    assert client.post(BASE + "/observations", headers=HEADERS, json=body).status_code == 200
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
    current = read(client)
    before = stored_row(config)
    monkeypatch.setattr(SqliteSessionStore, "save", lambda *args: pytest.fail("Replay saved state"))
    reopened = client_for(config)
    response = reopened.post(BASE + "/observations", headers=HEADERS, json=body)
    assert response.status_code == 200
    assert response.json() == current
    changed = reopened.post(BASE + "/observations", headers=HEADERS,
                            json={**body, "text": "Changed"})
    assert changed.json()["detail"]["code"] == "OBSERVATION_REQUEST_CONFLICT"
    fresh = reopened.post(BASE + "/observations", headers=HEADERS,
                          json={**body, "request_id": "new-request"})
    assert fresh.json()["detail"]["code"] == "SESSION_CLOSED"
    assert stored_row(config) == before


@pytest.mark.parametrize("kind,field,default", [
    ("woland_interjection", "satire_notes", ""),
    ("anomalon_postcard", "coordinates", "Compute Boundary"),
])
def test_effective_defaults_have_same_retry_identity(configured, kind, field, default):
    client, config, _ = configured
    body = command(client, kind=kind)
    first = client.post(BASE + "/observations", headers=HEADERS, json=body)
    assert first.status_code == 200
    before = stored_row(config)
    replay = client.post(BASE + "/observations", headers=HEADERS, json={**body, field: default})
    assert replay.status_code == 200
    assert stored_row(config) == before
    if kind == "anomalon_postcard":
        changed = client.post(BASE + "/observations", headers=HEADERS, json={**body, field: ""})
        assert changed.json()["detail"]["code"] == "OBSERVATION_REQUEST_CONFLICT"


def test_missing_id_keeps_append_behavior_and_replay_returns_latest_view(configured):
    client, config, _ = configured
    keyed = command(client)
    client.post(BASE + "/observations", headers=HEADERS, json=keyed)
    unkeyed = {k: v for k, v in keyed.items() if k != "request_id"}
    for _ in range(2):
        assert client.post(BASE + "/observations", headers=HEADERS, json=unkeyed).status_code == 200
    latest = read(client)
    assert len(latest["observations"]["woland_interjections"]) == 3
    before = stored_row(config)
    response = client.post(BASE + "/observations", headers=HEADERS, json=keyed)
    assert response.json() == latest
    assert stored_row(config) == before


def test_same_id_is_scoped_to_each_session(configured):
    client, config, _ = configured
    body = command(client)
    client.post(BASE + "/observations", headers=HEADERS, json=body)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        context = store.get(SID).decision.context
        CouncilDeliberationWorkflow(store, uow).convene_session(
            context.council_id, "Second session", "second", context=context,
        )
    finally:
        uow.close()
    response = client.post("/api/councils/meetings/observations?session_id=second",
                           headers=HEADERS, json={**body, "text": "Different session text"})
    assert response.status_code == 200
    assert response.json()["observations"]["woland_interjections"][0]["proposition"] == "Different session text"
    assert read(client)["observations"]["woland_interjections"][0]["proposition"] == body["text"]


def test_failed_save_rolls_back_record_and_id_then_retry_succeeds(configured, monkeypatch):
    client, config, _ = configured
    body = command(client)
    before = stored_row(config)
    original = SqliteSessionStore.save

    def fail_after_save(self, session):
        original(self, session)
        raise DomainInvariantError("INJECTED_SAVE_FAILURE")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fail_after_save)
        assert client.post(BASE + "/observations", headers=HEADERS, json=body).status_code == 409
    assert stored_row(config) == before
    response = client.post(BASE + "/observations", headers=HEADERS, json=body)
    assert response.status_code == 200
    assert len(response.json()["observations"]["woland_interjections"]) == 1


@pytest.mark.parametrize("request_id,status", [(True, 422), ("", 422), (" padded ", 409)])
def test_invalid_id_refuses_without_write(configured, request_id, status):
    client, config, _ = configured
    before = stored_row(config)
    response = client.post(BASE + "/observations", headers=HEADERS,
                           json=command(client, request_id=request_id))
    assert response.status_code == status
    assert stored_row(config) == before


def test_replays_still_require_auth_and_valid_commands(configured):
    client, config, _ = configured
    body = command(client)
    client.post(BASE + "/observations", headers=HEADERS, json=body)
    before = stored_row(config)
    assert client.post(BASE + "/observations", json=body).status_code == 401
    assert client.post(BASE + "/observations", headers=HEADERS,
                       json={**body, "text": "  "}).status_code == 409
    assert stored_row(config) == before


def test_v1_observation_envelope_is_read_and_upgraded_without_invented_ids(configured):
    client, config, _ = configured
    body = command(client)
    unkeyed = {k: v for k, v in body.items() if k != "request_id"}
    client.post(BASE + "/observations", headers=HEADERS, json=unkeyed)
    with sqlite3.connect(config.database_path) as connection:
        raw = connection.execute("SELECT observations_json FROM council_sessions WHERE session_id=?",
                                 (SID,)).fetchone()[0]
        current = json.loads(raw)
        old = {"schema": "oegov-observations-v1", **{
            key: current[key] for key in ("session_id", "context_digest", "records")
        }}
        connection.execute("UPDATE council_sessions SET observations_json=? WHERE session_id=?",
                           (json.dumps(old), SID))
    assert len(read(client_for(config))["observations"]["woland_interjections"]) == 1
    assert client.post(BASE + "/observations", headers=HEADERS, json=body).status_code == 200
    assert len(read(client)["observations"]["woland_interjections"]) == 2
    assert client.post(BASE + "/observations", headers=HEADERS, json=body).status_code == 200
    assert len(read(client)["observations"]["woland_interjections"]) == 2


@pytest.mark.parametrize("bad", [None, [], {"request-1": True}, {"request-1": "A" * 64},
                                  {" bad ": "f" * 64}, "missing"])
def test_malformed_v2_request_map_refuses_read_and_write(configured, bad):
    client, config, _ = configured
    body = command(client)
    client.post(BASE + "/observations", headers=HEADERS, json=body)
    with sqlite3.connect(config.database_path) as connection:
        raw = connection.execute("SELECT observations_json FROM council_sessions WHERE session_id=?",
                                 (SID,)).fetchone()[0]
        current = json.loads(raw)
        payload = {"schema": "oegov-observations-v2", **{
            key: current[key] for key in ("session_id", "context_digest", "records", "requests")
        }}
        if bad == "missing":
            del payload["requests"]
        else:
            payload["requests"] = bad
        connection.execute("UPDATE council_sessions SET observations_json=? WHERE session_id=?",
                           (json.dumps(payload), SID))
    before = stored_row(config)
    for response in (client.get(BASE + "/decision", headers=HEADERS),
                     client.post(BASE + "/observations", headers=HEADERS, json=body)):
        assert response.status_code == 500
        assert response.json()["detail"]["code"] == "INVALID_STORED_OBSERVATIONS"
    assert stored_row(config) == before


@pytest.mark.parametrize("conflict", [False, True])
def test_two_transactions_with_same_id_append_once(configured, conflict):
    client, config, _ = configured
    context = Digest.sha256(read(client)["context_digest"])
    ready, initialize = Barrier(2), Lock()

    def submit(index):
        uow = SqliteGovernanceUnitOfWork(str(config.database_path))
        try:
            # Serialize inherited schema initialization, then race the actual workflow transactions.
            with initialize:
                uow.connection
            ready.wait(timeout=10)
            workflow = CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow)
            workflow.record_observation(SID, context, "woland_interjection",
                                        f"Text {index if conflict else 0}", request_id="concurrent")
            return "accepted"
        except DomainInvariantError as exc:
            return exc.code
        finally:
            uow.close()

    with ThreadPoolExecutor(max_workers=2) as pool:
        outcomes = sorted(pool.map(submit, (0, 1)))
    expected = ["OBSERVATION_REQUEST_CONFLICT", "accepted"] if conflict else ["accepted", "accepted"]
    assert outcomes == expected
    assert len(read(client)["observations"]["woland_interjections"]) == 1
