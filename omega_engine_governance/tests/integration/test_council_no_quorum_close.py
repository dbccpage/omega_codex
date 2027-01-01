"""Durable no-quorum closure controls. AuthorityEffect: None."""

import hashlib
import json
import sqlite3
from contextlib import closing
from dataclasses import replace
from datetime import timedelta

import pytest

from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.frontend.api import council_decisions as api
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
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

configured = http.configured


def _body(context, **changes):
    return {"context_digest": context, "motion_text": http.MOTION,
            "request_id": "no-quorum-once", **changes}


def _close(client, context, *, query=False, sid=http.SID, **changes):
    url = "/api/councils/meetings/no-quorum" if query else f"/api/councils/meetings/{sid}/no-quorum"
    return client.post(url, params={"session_id": sid} if query else None,
                       headers=http.HEADERS, json=_body(context, **changes))


def _vote(client, grants, choices=("AYE",)):
    ballots = [http.ballot(grant, choice) for grant, choice in zip(grants, choices, strict=False)]
    response = client.post(http.BASE + "/votes", headers=http.HEADERS, json={"ballots": ballots})
    assert response.status_code == 200, response.text
    return ballots


def _snapshot(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.row_factory = sqlite3.Row
        return {table: [dict(row) for row in connection.execute(f"SELECT * FROM {table} ORDER BY rowid")]
                for table in ("council_sessions", "governance_events", "governance_outbox")}


def _row(config, sid=http.SID):
    return next(row for row in _snapshot(config)["council_sessions"] if row["session_id"] == sid)


def _change(config, **fields):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute(f"UPDATE council_sessions SET {', '.join(key + '=?' for key in fields)} "
                           "WHERE session_id=?", (*fields.values(), http.SID))
        connection.commit()


def _hash(payload):
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    return hashlib.sha256(raw).hexdigest()


def _metadata(context, ballots):
    receipt = _hash({"schema": "oegov-standard-decision-v1", "session_id": http.SID,
                     "context_digest": context, "outcome": "NO_QUORUM", "authority_effect": "None",
                     "ballots": [{"scheme": "oegov-ballot-hmac-sha256-v1", **ballot}
                                 for ballot in sorted(ballots, key=lambda b: b["seat_id"])]})
    command = _hash({"schema": "oegov-finalization-command-v3", "kind": "CLOSE_NO_QUORUM",
                     "session_id": http.SID, "request_id": "no-quorum-once", "context_digest": context,
                     "motion_digest": hashlib.sha256(http.MOTION.encode()).hexdigest(),
                     "decision_receipt_digest": receipt})
    return {"schema": "oegov-finalization-request-v3", "kind": "CLOSE_NO_QUORUM",
            "request_id": "no-quorum-once", "command_digest": command, "decision_receipt_digest": receipt}


def _refused(response, code, status=409):
    assert response.status_code == status, response.text
    assert response.json() == {"detail": {"code": code}}
    assert response.headers["Cache-Control"] == "no-store"


def _forbidden(*args, **kwargs):
    pytest.fail("No-quorum closure audited, or historical replay authenticated or saved")


@pytest.mark.parametrize("query", [False, True])
def test_zero_votes_close_no_quorum_through_public_route(configured, monkeypatch, query):
    client, config, _ = configured
    # Preserve a host-provisioned exact motion, as well as the frozen motion digest.
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        session = store.get(http.SID)
        session.motion_text = http.MOTION
        with uow:
            store.save(session)
    finally:
        uow.close()
    before = http.read(client)
    expected = _metadata(before["context_digest"], [])
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    response = _close(client, before["context_digest"], query=query)
    assert response.status_code == 200, response.text
    result = response.json()
    assert result["status"] == "CLOSED_NO_QUORUM" and result["outcome"] == "NO_QUORUM"
    assert result["no_quorum_close"] == {"receipt_digest": expected["decision_receipt_digest"]}
    assert result["storage_revision"] == before["storage_revision"] + 1
    assert result["decree"] is None and result["rejection"] is None and result["authority_effect"] == "None"
    for key in ("motion_text", "context", "context_digest", "ballots", "observations", "observation_history", "attendance"):
        assert result[key] == before[key]
    assert json.loads(_row(config)["finalization_request_json"]) == expected
    saved = _snapshot(config)
    assert http.read(http.client_for(config)) == result
    assert _snapshot(config) == saved


def test_one_retained_ballot_has_an_independently_bound_no_quorum_receipt(configured):
    client, config, grants = configured
    ballots = _vote(client, grants)
    context = http.read(client)["context_digest"]
    response = _close(client, context)
    assert response.status_code == 200, response.text
    assert json.loads(_row(config)["finalization_request_json"]) == _metadata(context, ballots)


@pytest.mark.parametrize("choices", [("AYE", "AYE"), ("NAY", "NAY")])
def test_supported_and_rejected_outcomes_cannot_close_without_quorum(configured, choices):
    client, config, grants = configured
    _vote(client, grants, choices)
    before = _snapshot(config)
    _refused(_close(client, http.read(client)["context_digest"]), "NO_QUORUM_REQUIRED")
    assert _snapshot(config) == before


def test_zero_ballots_still_require_host_authenticator(configured):
    _, config, _ = configured
    before = _snapshot(config)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        context = store.get(http.SID).decision.context.digest
        with pytest.raises(DomainInvariantError) as error:
            CouncilDeliberationWorkflow(store, uow).close_without_quorum(
                http.SID, context, http.MOTION, request_id="no-quorum-once",
            )
        assert error.value.code == "VOTE_AUTHENTICATOR_REQUIRED"
    finally:
        uow.close()
    assert _snapshot(config) == before


@pytest.mark.parametrize("state", ["revoked", "expired", "forged-proof"])
def test_first_close_rechecks_retained_ballot_authorization(configured, state):
    client, config, grants = configured
    _vote(client, grants)
    context = http.read(client)["context_digest"]
    auth = ConfiguredVoteAuthenticator(grants, clock=lambda: http.NOW + timedelta(hours=2 if state == "expired" else 0))
    if state == "revoked":
        auth.revoke(grants[0].grant_id)
    if state == "forged-proof":
        decision = json.loads(_row(config)["decision_json"])
        decision["ballots"][0]["signature"] = "0" * 64
        _change(config, decision_json=json.dumps(decision))
    before = _snapshot(config)
    code = {"revoked": "VOTE_GRANT_REFUSED", "expired": "VOTE_GRANT_EXPIRED",
            "forged-proof": "VOTE_AUTHENTICATION_FAILED"}[state]
    _refused(_close(http.client_for(replace(config, authenticator=auth)), context), code, 403)
    assert _snapshot(config) == before


@pytest.mark.parametrize("changes,code", [({"motion_text": http.MOTION + " "}, "MOTION_CONTENT_MISMATCH"),
                                          ({"context_digest": "0" * 64}, "DECISION_CONTEXT_MISMATCH")])
def test_first_close_requires_exact_bound_inputs(configured, changes, code):
    client, config, _ = configured
    before = _snapshot(config)
    _refused(_close(client, http.read(client)["context_digest"], **changes), code)
    assert _snapshot(config) == before


@pytest.mark.parametrize("expired", [False, True], ids=["revoked", "expired"])
def test_terminal_retry_is_historical_and_fresh_actions_stay_closed(configured, monkeypatch, expired):
    client, config, grants = configured
    _vote(client, grants)
    context = http.read(client)["context_digest"]
    prior = {
        "observations": {"context_digest": context, "kind": "woland_interjection", "text": "Historical", "request_id": "observation"},
        "attendance": {"context_digest": context, "target_type": "SEAT", "target_id": "A", "presence": "PRESENT", "request_id": "attendance"},
    }
    for route, body in prior.items():
        assert client.post(http.BASE + "/" + route, headers=http.HEADERS, json=body).status_code == 200
    first = _close(client, context)
    assert first.status_code == 200, first.text
    auth = ConfiguredVoteAuthenticator(grants, clock=lambda: http.NOW + timedelta(hours=2 if expired else 0))
    if not expired:
        auth.revoke(grants[0].grant_id)
    monkeypatch.setattr(auth, "verify", _forbidden)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    restarted = http.client_for(replace(config, authenticator=auth))
    before = _snapshot(config)
    replay = _close(restarted, context, query=True)
    assert replay.status_code == 200 and replay.json() == first.json()
    assert http.read(restarted) == first.json()
    for route, body in prior.items():
        old = restarted.post(http.BASE + "/" + route, headers=http.HEADERS, json=body)
        assert old.status_code == 200 and old.json() == first.json()
        _refused(restarted.post(http.BASE + "/" + route, headers=http.HEADERS,
                               json={**body, "request_id": "fresh"}), "SESSION_CLOSED")
    _refused(restarted.post(http.BASE + "/votes", headers=http.HEADERS,
                           json={"ballots": [http.ballot(grants[1])]}), "SESSION_CLOSED")
    for route in ("decision", "rejection"):
        body = {"motion_text": http.MOTION, "request_id": "no-quorum-once"}
        if route == "rejection":
            body["context_digest"] = context
        _refused(restarted.post(http.BASE + "/" + route, headers=http.HEADERS, json=body), "SESSION_CLOSED")
    _refused(restarted.post(http.BASE + "/verification", headers=http.HEADERS,
                           json={"context_digest": context}), "FINALIZED_PROPOSAL_REQUIRED")
    for changes, code in (({"motion_text": http.MOTION + " "}, "FINALIZATION_REQUEST_CONFLICT"),
                          ({"context_digest": "0" * 64}, "FINALIZATION_REQUEST_CONFLICT"),
                          ({"request_id": "different"}, "SESSION_CLOSED")):
        _refused(_close(restarted, context, **changes), code)
    assert _snapshot(config) == before


@pytest.mark.parametrize("route,choice", [("decision", "AYE"), ("rejection", "NAY")])
def test_other_finalization_kind_cannot_replay_as_no_quorum(configured, route, choice):
    client, config, grants = configured
    _vote(client, grants, (choice, choice))
    context = http.read(client)["context_digest"]
    body = _body(context)
    if route == "decision":
        del body["context_digest"]
    assert client.post(http.BASE + "/" + route, headers=http.HEADERS, json=body).status_code == 200
    before = _snapshot(config)
    _refused(_close(client, context), "SESSION_CLOSED")
    assert _snapshot(config) == before


def test_sql_write_failure_rolls_back_record_and_revision(configured, monkeypatch):
    client, config, _ = configured
    context = http.read(client)["context_digest"]
    before, save = _snapshot(config), SqliteSessionStore.save

    def fail_after_save(store, session):
        save(store, session)
        raise DomainInvariantError("INJECTED_WRITE_FAILURE")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fail_after_save)
        _refused(_close(client, context), "INJECTED_WRITE_FAILURE")
    assert _snapshot(config) == before
    assert _close(client, context).status_code == 200


@pytest.mark.parametrize("query", [False, True])
def test_operator_authentication_precedes_body_parse_and_storage(configured, monkeypatch, query):
    client, config, _ = configured
    before = _snapshot(config)
    monkeypatch.setattr(api, "SqliteGovernanceUnitOfWork", _forbidden)
    url = "/api/councils/meetings/no-quorum" if query else http.BASE + "/no-quorum"
    for headers, status, code in (({}, 401, "OPERATOR_CREDENTIAL_REQUIRED"),
                                  ({"Authorization": "Bearer wrong"}, 403, "OPERATOR_CREDENTIAL_REFUSED")):
        _refused(client.post(url, params={"session_id": http.SID} if query else None,
                             headers=headers, content=b"{bad"), code, status)
    assert _snapshot(config) == before


@pytest.mark.parametrize("mutation", ["missing-key", "extra-outcome", "malformed-json"])
def test_malformed_request_does_not_write(configured, mutation):
    client, config, _ = configured
    body = _body(http.read(client)["context_digest"])
    if mutation == "missing-key":
        del body["request_id"]
    elif mutation == "extra-outcome":
        body["outcome"] = "NO_QUORUM"
    before = _snapshot(config)
    args = {"content": b"{bad"} if mutation == "malformed-json" else {"json": body}
    _refused(client.post(http.BASE + "/no-quorum", headers=http.HEADERS, **args), "INVALID_DECISION_REQUEST", 422)
    assert _snapshot(config) == before


@pytest.mark.parametrize("mutation", ["missing", "command", "receipt", "v1-kind", "v2-kind",
                                      "duplicate-json", "active-state", "veto-reason", "ballot-proof"])
def test_corrupt_metadata_refuses_get_and_replay_without_writes(configured, mutation):
    client, config, grants = configured
    _vote(client, grants)
    context = http.read(client)["context_digest"]
    assert _close(client, context).status_code == 200
    record = json.loads(_row(config)["finalization_request_json"])
    changes = _corrupt(config, record, mutation)
    _change(config, **changes)
    before = _snapshot(config)
    _refused(client.get(http.BASE + "/decision", headers=http.HEADERS), "INVALID_STORED_FINALIZATION_REQUEST", 500)
    _refused(_close(client, context), "INVALID_STORED_FINALIZATION_REQUEST", 500)
    assert _snapshot(config) == before


def _corrupt(config, record, mutation):
    scalars = {"missing": {"finalization_request_json": None}, "active-state": {"status": "DELIBERATING"},
               "veto-reason": {"blackrod_veto_reason": "Contradiction"}}
    if mutation in scalars:
        return scalars[mutation]
    if mutation == "ballot-proof":
        decision = json.loads(_row(config)["decision_json"])
        decision["ballots"][0]["signature"] = "0" * 64
        return {"decision_json": json.dumps(decision)}
    if mutation == "v1-kind":
        record = {"schema": "oegov-finalization-request-v1", "request_id": record["request_id"],
                  "command_digest": record["command_digest"]}
    elif mutation == "v2-kind":
        record.update(schema="oegov-finalization-request-v2", kind="CLOSE_REJECTED")
    elif mutation in ("command", "receipt"):
        record["command_digest" if mutation == "command" else "decision_receipt_digest"] = "0" * 64
    raw = json.dumps(record)
    if mutation == "duplicate-json":
        raw = raw[:-1] + ',"kind":"CLOSE_NO_QUORUM"}'
    return {"finalization_request_json": raw}


def test_valid_close_record_cannot_be_transplanted_between_sessions(configured):
    client, config, _ = configured
    context = http.read(client)["context_digest"]
    assert _close(client, context).status_code == 200
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        source = store.get(http.SID)
        CouncilDeliberationWorkflow(store, uow).convene_session(
            "LogosTechne", "Other meeting", "donor", context=source.decision.context,
        )
    finally:
        uow.close()
    assert _close(client, context, sid="donor").status_code == 200
    _change(config, finalization_request_json=_row(config, "donor")["finalization_request_json"])
    before = _snapshot(config)
    _refused(_close(client, context), "INVALID_STORED_FINALIZATION_REQUEST", 500)
    assert _snapshot(config) == before


def test_no_quorum_raw_string_status_cannot_bypass_direct_terminal_guards(configured):
    client, config, _ = configured
    assert _close(client, http.read(client)["context_digest"]).status_code == 200
    before = _snapshot(config)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        for method in ("woland_interjects", "ratify_resolution", "apply_blackrod_veto", "close_rejected_proposal", "close_without_quorum"):
            session = SqliteSessionStore(uow).get(http.SID)
            session.status = "CLOSED_NO_QUORUM"
            with pytest.raises(DomainInvariantError) as error:
                getattr(session, method)("Cannot replace closure")
            assert error.value.code == "SESSION_CLOSED"
    finally:
        uow.close()
    assert _snapshot(config) == before
