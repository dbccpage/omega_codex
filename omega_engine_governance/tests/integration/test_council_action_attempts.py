"""Retain independent downstream readback without dispatching an action."""

import hashlib
import hmac
import json
import sqlite3
from contextlib import closing
from dataclasses import replace
from datetime import timedelta
from types import SimpleNamespace

import pytest

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_warrant import (
    QueuedHaltRequest,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.infrastructure.blackrod_enforcement.oeos_queued_halt import (
    OeosTaskReadback,
)
from omega_engine_governance.infrastructure.council_deliberation.configured_action_owner_response_authenticator import (
    ConfiguredActionOwnerResponseAuthenticator,
    OwnerResponseGrant,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import test_blackrod_queued_halt as halts
from omega_engine_governance.tests.integration import test_council_action_owner_responses as owners
from omega_engine_governance.tests.integration import test_council_action_proposals as actions
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import (
    test_council_finalization_retries as finalization,
)
from omega_engine_governance.use_cases.blackrod_enforcement.queued_halt_workflow import (
    QueuedHaltWorkflow,
)

halt_host = halts.host
COMMAND_FIELDS = ("action_id", "attempt_id", "proposal_command_digest", "owner_response_digest",
                  "downstream_request_id", "downstream_request_digest", "expected_incident_revision")


def _canonical(payload):
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def _hash(payload):
    return hashlib.sha256(_canonical(payload)).hexdigest()


def _bound_request(view, mandate, **binding_changes):
    action = view["action_proposals"]["entries"][0]
    unsigned = {key: value for key, value in halts._signed_request_payload(mandate).items()
                if key not in {"signature", "evidence_digest"}}
    binding = {"schema": "oegov-action-attempt-binding-v1", "session_id": view["session_id"],
        "context_digest": view["context_digest"], "source_receipt_digest": view["decree"]["receipt_digest"],
        "action_id": action["action_id"], "proposal_command_digest": action["command_digest"],
        "owner_response_digest": action["owner_response"]["response_digest"], "attempt_id": "attempt-1",
        "queued_halt_request": unsigned, **binding_changes}
    payload = {**unsigned, "evidence_digest": "sha256:" + _hash(binding)}
    payload["signature"] = hmac.digest(halts.KEY, halts._canonical(payload), "sha256").hex()
    return QueuedHaltRequest.from_payload(payload)


def _case(host, choice="ACCEPT"):
    client, config, proposal = owners._proposed(host.governance_path)
    view = http.read(client)
    action = view["action_proposals"]["entries"][0]
    grant = OwnerResponseGrant("owner-grant", host.mandate.principal_id, http.SID,
        Digest.sha256(view["context_digest"]), action["action_id"], Digest.sha256(action["command_digest"]),
        http.NOW + timedelta(hours=1), owners.KEY)
    auth = ConfiguredActionOwnerResponseAuthenticator((grant,), clock=lambda: http.NOW)
    readback = OeosTaskReadback(host.task_path, clock=lambda: halts.NOW)
    config = replace(config, owner_response_authenticator=auth,
                     action_attempt_reader=host.incidents, action_attempt_readback=readback)
    client = http.client_for(config)
    owner_body = owners._body(view, principal_id=host.mandate.principal_id, response=choice or "ACCEPT")
    if choice:
        assert owners._post(client, owner_body).status_code == 200
    accepted = http.read(client)
    request = _bound_request(accepted, host.mandate) if choice else host.request
    return SimpleNamespace(host=host, client=client, config=config, readback=readback, request=request,
                           proposal=proposal, owner_body=owner_body, accepted=accepted)


@pytest.fixture
def case(halt_host):
    return _case(halt_host)


def _body(case, view=None, **changes):
    view = case.accepted if view is None else view
    action = view["action_proposals"]["entries"][0]
    incident = case.host.incidents.get(case.request.request_id)
    return {"request_id": "capture-once", "expected_storage_revision": view["storage_revision"],
        "context_digest": view["context_digest"], "action_id": action["action_id"], "attempt_id": "attempt-1",
        "proposal_command_digest": action["command_digest"],
        "owner_response_digest": action.get("owner_response", {}).get("response_digest", "a" * 64),
        "downstream_request_id": case.request.request_id, "downstream_request_digest": case.request.canonical_digest,
        "expected_incident_revision": incident.revision if incident else 1, **changes}


def _post(case, body, *, query=False, client=None):
    return (client or case.client).post(
        "/api/councils/meetings/action-attempts" if query else http.BASE + "/action-attempts",
        params={"session_id": http.SID} if query else None, headers=http.HEADERS, json=body)


def _execute(case):
    incident = halts._workflow(case.host, task_readback=case.readback).execute(case.request)
    assert incident.status == "OBSERVED_APPLIED"
    return incident


def _reserve(case):
    before = case.readback.read(case.request.task_id, expected_version=case.request.expected_version)
    incident, created = case.host.incidents.reserve(case.request, case.host.mandate, before)
    assert created
    return incident


def _snapshot(case):
    return (halts._governance_snapshot(case.host.governance_path),
            halts._task_snapshot(case.host.task_path), case.host.queue.snapshot())


def _stored(case):
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        return connection.execute("SELECT action_attempts_json FROM council_sessions WHERE session_id=?",
                                  (http.SID,)).fetchone()[0]


def _write_stored(case, raw):
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        connection.execute("UPDATE council_sessions SET action_attempts_json=? WHERE session_id=?", (raw, http.SID))
        connection.commit()


def _forbidden(*args, **kwargs):
    pytest.fail("Readback annotation dispatched, reconciled, authenticated, or wrote during replay")


@pytest.mark.parametrize("query", [False, True], ids=["path", "query"])
def test_public_attempt_capture_uses_an_accepted_action(case, monkeypatch, query):
    other = halts._task_snapshot(case.host.task_path, "task-002")
    incident = _execute(case)
    body, before = _body(case), finalization._snapshot(case.host.governance_path)
    effect_snapshot, queue = halts._task_snapshot(case.host.task_path), case.host.queue.snapshot()
    monkeypatch.setattr(QueuedHaltWorkflow, "execute", _forbidden)
    monkeypatch.setattr(case.host.control, "cancel", _forbidden)
    monkeypatch.setattr(case.host.incidents, "finish", _forbidden)
    monkeypatch.setattr(case.config.authenticator, "verify", _forbidden)
    monkeypatch.setattr(case.config.owner_response_authenticator, "authorize", _forbidden)
    actual_read, captures = case.readback.read, []

    def read_outside_transaction(*args, **kwargs):
        with closing(sqlite3.connect(case.host.governance_path, timeout=0)) as connection:
            connection.execute("BEGIN IMMEDIATE")
            connection.rollback()
        result = actual_read(*args, **kwargs)
        captures.append(result.to_payload())
        return result

    monkeypatch.setattr(case.readback, "read", read_outside_transaction)
    response = _post(case, body, query=query)
    assert response.status_code == 200, response.text
    reopened = http.read(http.client_for(case.config))
    assert reopened == response.json()
    assert len(captures) == 1
    entry = {"sequence": 1, "request_id": body["request_id"],
        "expected_storage_revision": body["expected_storage_revision"],
        "command": {key: body[key] for key in COMMAND_FIELDS},
        "command_digest": _hash({"schema": "oegov-action-attempt-command-v1", "session_id": http.SID, **body}),
        "incident": incident.to_payload(), "readback": captures[0], "result": "OBSERVED_QUEUED_CANCELLATION"}
    entry["record_digest"] = _hash({"schema": "oegov-action-attempt-record-v1", "session_id": http.SID,
                                  "context_digest": body["context_digest"], **entry})
    assert reopened["action_attempts"] == {"provenance": "CONFIGURED_DOWNSTREAM_READBACK",
        "authority_effect": "None", "entries": [entry]}
    assert json.loads(_stored(case)) == {"schema": "oegov-action-attempts-v1", "session_id": http.SID,
                                      "context_digest": body["context_digest"], "entries": [entry]}
    assert reopened["action_proposals"]["entries"] == [
        {**case.accepted["action_proposals"]["entries"][0], "execution": "OBSERVED_QUEUED_CANCELLATION"}]
    assert reopened["storage_revision"] == body["expected_storage_revision"] + 1
    assert {k: v for k, v in reopened.items() if k not in {"action_attempts", "action_proposals", "storage_revision"}} == {
        k: v for k, v in case.accepted.items() if k not in {"action_attempts", "action_proposals", "storage_revision"}}
    after = finalization._snapshot(case.host.governance_path)
    assert after["governance_events"] == before["governance_events"]
    assert after["governance_outbox"] == before["governance_outbox"]
    assert {k: v for k, v in after["council_sessions"][0].items()
            if k not in {"action_attempts_json", "storage_revision", "updated_at"}} == {
        k: v for k, v in before["council_sessions"][0].items()
        if k not in {"action_attempts_json", "storage_revision", "updated_at"}}
    assert case.host.incidents.get(case.request.request_id) == incident
    assert halts._task_snapshot(case.host.task_path) == effect_snapshot
    assert halts._task_snapshot(case.host.task_path, "task-002") == other
    assert case.host.queue.snapshot() == queue == ("task-002",)
    assert case.host.runner.calls == []


def test_captured_attempt_does_not_block_later_proposal_or_owner_response(case):
    _execute(case)
    captured = _post(case, _body(case))
    assert captured.status_code == 200, captured.text
    retained = captured.json()["action_attempts"]
    proposal = actions._body(captured.json(), action_id="second-action", request_id="second-proposal")
    proposed = actions._post(case.client, proposal)
    assert proposed.status_code == 200, proposed.text
    second = proposed.json()["action_proposals"]["entries"][1]
    grant = OwnerResponseGrant("second-owner-grant", case.host.mandate.principal_id, http.SID,
        Digest.sha256(proposed.json()["context_digest"]), second["action_id"], Digest.sha256(second["command_digest"]),
        http.NOW + timedelta(hours=1), owners.KEY)
    config = replace(case.config, owner_response_authenticator=ConfiguredActionOwnerResponseAuthenticator(
        (grant,), clock=lambda: http.NOW))
    body = owners._body(proposed.json(), action_id=second["action_id"], proposal_command_digest=second["command_digest"],
        principal_id=grant.principal_id, grant_id=grant.grant_id, request_id="second-owner-response")
    accepted = owners._post(http.client_for(config), body)
    assert accepted.status_code == 200, accepted.text
    assert accepted.json()["action_attempts"] == retained
    assert accepted.json()["action_proposals"]["entries"][1]["acceptance"] == "ACCEPTED"


@pytest.mark.parametrize("status", ["REQUESTED", "UNKNOWN", "REFUSED"])
def test_pending_or_refused_incident_is_unconfirmed_and_never_reconciled(case, monkeypatch, status):
    incident = _reserve(case)
    if status != "REQUESTED":
        incident = case.host.incidents.finish(case.request.request_id, status=status, after=None,
                                             residual_code="CONTROL_NOT_OBSERVED")
    body, before = _body(case), _snapshot(case)
    monkeypatch.setattr(QueuedHaltWorkflow, "execute", _forbidden)
    monkeypatch.setattr(case.host.control, "cancel", _forbidden)
    monkeypatch.setattr(case.host.incidents, "finish", _forbidden)
    response = _post(case, body)
    assert response.status_code == 200, response.text
    entry = response.json()["action_attempts"]["entries"][0]
    assert entry["result"] == "UNCONFIRMED" and entry["readback"]["state"] == "QUEUED"
    assert entry["incident"] == incident.to_payload()
    assert _snapshot(case)[1:] == before[1:]
    assert case.host.incidents.get(case.request.request_id) == incident


def test_later_capture_observes_real_effect_without_reconciling_incident_and_old_retry_is_read_only(case, monkeypatch):
    incident = _reserve(case)
    first = _body(case)
    initial = _post(case, first)
    assert initial.status_code == 200, initial.text
    case.host.control.cancel(case.request)
    second = _body(case, initial.json(), request_id="capture-again")
    captured = _post(case, second)
    assert captured.status_code == 200, captured.text
    entries = captured.json()["action_attempts"]["entries"]
    assert entries[0] == initial.json()["action_attempts"]["entries"][0]
    assert [entry["result"] for entry in entries] == ["UNCONFIRMED", "OBSERVED_QUEUED_CANCELLATION"]
    assert [entry["sequence"] for entry in entries] == [1, 2]
    assert entries[1]["incident"] == incident.to_payload()
    assert case.host.incidents.get(case.request.request_id) == incident
    snapshot = _snapshot(case)
    client = http.client_for(replace(case.config, action_attempt_reader=None, action_attempt_readback=None,
                                    owner_response_authenticator=None))
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    monkeypatch.setattr(case.host.incidents, "get", _forbidden)
    monkeypatch.setattr(case.readback, "read", _forbidden)
    assert _post(case, first, client=client).json() == captured.json()
    assert http.read(client) == captured.json()
    actions._error(_post(case, {**first, "attempt_id": "changed"}, client=client), "ACTION_ATTEMPT_REQUEST_CONFLICT")
    assert _snapshot(case) == snapshot


@pytest.mark.parametrize("choice", [None, "DECLINE"], ids=["absent", "declined"])
def test_owner_acceptance_is_required_before_any_downstream_read(halt_host, monkeypatch, choice):
    case = _case(halt_host, choice)
    body, before = _body(case), _snapshot(case)
    monkeypatch.setattr(case.host.incidents, "get", _forbidden)
    monkeypatch.setattr(case.readback, "read", _forbidden)
    actions._error(_post(case, body), "ACTION_ATTEMPT_ACCEPTANCE_REQUIRED")
    assert _snapshot(case) == before


@pytest.mark.parametrize("field,value,code", [
    ("context_digest", "b" * 64, "ACTION_ATTEMPT_CONTEXT_MISMATCH"),
    ("action_id", "missing-action", "ACTION_ATTEMPT_PROPOSAL_REQUIRED"),
    ("proposal_command_digest", "b" * 64, "ACTION_ATTEMPT_PROPOSAL_MISMATCH"),
    ("owner_response_digest", "b" * 64, "ACTION_ATTEMPT_ACCEPTANCE_MISMATCH"),
    ("expected_storage_revision", 1, "SESSION_REVISION_CONFLICT"),
])
def test_wrong_source_or_stale_revision_refuses_before_downstream_read(case, monkeypatch, field, value, code):
    body, before = _body(case, **{field: value}), _snapshot(case)
    monkeypatch.setattr(case.host.incidents, "get", _forbidden)
    monkeypatch.setattr(case.readback, "read", _forbidden)
    actions._error(_post(case, body), code)
    assert _snapshot(case) == before


@pytest.mark.parametrize("binding_field", ["session_id", "source_receipt_digest", "attempt_id"])
def test_otherwise_real_cancellation_cannot_be_transplanted_to_a_different_source(case, binding_field):
    value = "b" * 64 if binding_field == "source_receipt_digest" else "other-identity"
    case.request = _bound_request(case.accepted, case.host.mandate, **{binding_field: value})
    _execute(case)
    before = _snapshot(case)
    actions._error(_post(case, _body(case)), "ACTION_ATTEMPT_BINDING_MISMATCH")
    assert _snapshot(case) == before


def test_authorized_cancellation_by_another_principal_is_not_the_accepted_owners_attempt(case):
    mandate = replace(case.host.mandate, principal_id="another-authorized-operator")
    case.request = _bound_request(case.accepted, mandate)
    authorizer = halts.ConfiguredQueuedHaltAuthorizer((halts.QueuedHaltGrant(mandate, halts.KEY),),
                                                    clock=lambda: halts.NOW)
    incident = halts._workflow(case.host, authorizer=authorizer).execute(case.request)
    assert incident.status == "OBSERVED_APPLIED"
    before = _snapshot(case)
    actions._error(_post(case, _body(case)), "ACTION_ATTEMPT_PRINCIPAL_MISMATCH")
    assert _snapshot(case) == before


def test_attempt_identity_cannot_be_reused_for_another_downstream_request(case, monkeypatch):
    _execute(case)
    captured = _post(case, _body(case))
    assert captured.status_code == 200, captured.text
    body = _body(case, captured.json(), request_id="capture-another", downstream_request_id="other-request")
    before = _snapshot(case)
    monkeypatch.setattr(case.host.incidents, "get", _forbidden)
    actions._error(_post(case, body), "ACTION_ATTEMPT_ID_CONFLICT")
    assert _snapshot(case) == before


@pytest.mark.parametrize("field,value", [("downstream_request_digest", "sha256:" + "b" * 64),
                                        ("expected_incident_revision", 1)])
def test_exact_incident_pointer_is_required_before_readback(case, monkeypatch, field, value):
    _execute(case)
    body, before = _body(case, **{field: value}), _snapshot(case)
    monkeypatch.setattr(case.readback, "read", _forbidden)
    actions._error(_post(case, body), "ACTION_ATTEMPT_INCIDENT_MISMATCH")
    assert _snapshot(case) == before


@pytest.mark.parametrize("mode,code,status", [
    ("no-reader", "ACTION_ATTEMPT_SOURCE_UNAVAILABLE", 503),
    ("no-readback", "ACTION_ATTEMPT_SOURCE_UNAVAILABLE", 503),
    ("reader-error", "ACTION_ATTEMPT_SOURCE_UNAVAILABLE", 503),
    ("missing-incident", "ACTION_ATTEMPT_INCIDENT_NOT_FOUND", 409),
    ("readback-error", "ACTION_ATTEMPT_READBACK_UNAVAILABLE", 503),
    ("invalid-readback", "INVALID_ACTION_ATTEMPT_EVIDENCE", 409),
])
def test_unavailable_evidence_refuses_without_writes_or_private_error_echo(case, monkeypatch, mode, code, status):
    _reserve(case)
    body, before, config = _body(case), _snapshot(case), case.config

    def unavailable(*args, **kwargs):
        raise OSError("private-downstream-credential-sentinel")

    if mode.startswith("no-"):
        field = "action_attempt_reader" if mode == "no-reader" else "action_attempt_readback"
        config = replace(config, **{field: None})
    elif mode in {"reader-error", "missing-incident"}:
        monkeypatch.setattr(case.host.incidents, "get", unavailable if mode == "reader-error" else lambda _: None)
    else:
        monkeypatch.setattr(case.readback, "read", unavailable if mode == "readback-error" else lambda *a, **k: {})
    response = _post(case, body, client=http.client_for(config))
    actions._error(response, code, status)
    assert "sentinel" not in response.text
    assert _snapshot(case) == before


@pytest.mark.parametrize("field,value", [("repository", "other/repository"), ("prefix_tip", "sha256:" + "b" * 64)])
def test_valid_but_disconnected_readback_is_refused(case, monkeypatch, field, value):
    _reserve(case)
    observation = case.readback.read(case.request.task_id, expected_version=case.request.expected_version)
    disconnected = replace(observation, **{field: value})
    body, before = _body(case), _snapshot(case)
    monkeypatch.setattr(case.readback, "read", lambda *a, **k: disconnected)
    actions._error(_post(case, body), "ACTION_ATTEMPT_READBACK_MISMATCH")
    assert _snapshot(case) == before


def test_revision_change_during_readback_keeps_the_committed_winner(case, monkeypatch):
    _execute(case)
    body, read, winners = _body(case), case.readback.read, []

    def concurrent_proposal(*args, **kwargs):
        proposal = actions._body(http.read(case.client), action_id="other-action", request_id="other-proposal")
        response = actions._post(case.client, proposal)
        assert response.status_code == 200, response.text
        winners.append(_snapshot(case))
        return read(*args, **kwargs)

    monkeypatch.setattr(case.readback, "read", concurrent_proposal)
    actions._error(_post(case, body), "SESSION_REVISION_CONFLICT")
    assert _snapshot(case) == winners[0]
    assert http.read(case.client)["action_attempts"]["entries"] == []


def test_failed_postwrite_rolls_back_only_annotation_and_allows_exact_retry(case, monkeypatch):
    _execute(case)
    body, before, save = _body(case), _snapshot(case), SqliteSessionStore.save

    def fault_after_save(store, session):
        save(store, session)
        raise sqlite3.OperationalError("owned annotation rollback fault")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fault_after_save)
        response = _post(case, body)
        actions._error(response, "DECISION_STORAGE_UNAVAILABLE", 503)
        assert "owned annotation rollback fault" not in response.text
    assert _snapshot(case) == before
    assert _post(case, body).status_code == 200


@pytest.mark.parametrize("mutation", ["session", "context", "sequence-bool", "result-redigested",
                                     "revision-redigested", "binding-redigested", "readback-redigested", "duplicate-key"])
def test_corrupt_canonical_history_refuses_get_and_replay_without_writes(case, mutation):
    _execute(case)
    body = _body(case)
    assert _post(case, body).status_code == 200
    stored = json.loads(_stored(case))
    entry = stored["entries"][0]
    if mutation in {"session", "context"}:
        stored["session_id" if mutation == "session" else "context_digest"] = "foreign" if mutation == "session" else "b" * 64
    elif mutation == "sequence-bool":
        entry["sequence"] = True
    elif mutation == "result-redigested":
        entry["result"] = "UNCONFIRMED"
    elif mutation == "revision-redigested":
        entry["expected_storage_revision"] = case.owner_body["expected_storage_revision"]
    elif mutation == "binding-redigested":
        entry["command"]["attempt_id"] = "other-attempt"
    elif mutation == "readback-redigested":
        entry["readback"]["repository"] = "other/repository"
    if mutation.endswith("redigested"):
        entry["command_digest"] = _hash({"schema": "oegov-action-attempt-command-v1", "session_id": http.SID,
            "context_digest": body["context_digest"], "request_id": entry["request_id"],
            "expected_storage_revision": entry["expected_storage_revision"], **entry["command"]})
        entry["record_digest"] = _hash({"schema": "oegov-action-attempt-record-v1", "session_id": http.SID,
            "context_digest": body["context_digest"], **{k: v for k, v in entry.items() if k != "record_digest"}})
    raw = _canonical(stored).decode()
    if mutation == "duplicate-key":
        raw = raw.replace('"entries":', '"entries":[],"entries":', 1)
    _write_stored(case, raw)
    before = _snapshot(case)
    actions._error(case.client.get(http.BASE + "/decision", headers=http.HEADERS), "INVALID_STORED_ACTION_ATTEMPTS", 500)
    actions._error(_post(case, body), "INVALID_STORED_ACTION_ATTEMPTS", 500)
    assert _snapshot(case) == before


@pytest.mark.parametrize("change", [{"expected_storage_revision": True}, {"expected_incident_revision": "1"},
                                  {"result": "OBSERVED_QUEUED_CANCELLATION"}, {"downstream_request_digest": "a" * 64}])
def test_wire_cannot_supply_status_or_coerce_revision_and_digest(case, monkeypatch, change):
    body, before = _body(case, **change), _snapshot(case)
    monkeypatch.setattr(case.host.incidents, "get", _forbidden)
    actions._error(_post(case, body), "INVALID_DECISION_REQUEST", 422)
    assert _snapshot(case) == before


def test_additive_migration_preserves_existing_source_with_empty_attempt_history(case):
    before = finalization._snapshot(case.host.governance_path)
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        connection.execute("ALTER TABLE council_sessions DROP COLUMN action_attempts_json")
        connection.commit()
    uow = SqliteGovernanceUnitOfWork(str(case.host.governance_path))
    try:
        with uow:
            assert SqliteSessionStore(uow).get(http.SID).action_attempts == ()
    finally:
        uow.close()
    assert http.read(case.client)["action_attempts"] == {"provenance": "CONFIGURED_DOWNSTREAM_READBACK",
                                                        "authority_effect": "None", "entries": []}
    after = finalization._snapshot(case.host.governance_path)
    assert after["governance_events"] == before["governance_events"]
    assert after["governance_outbox"] == before["governance_outbox"]
    assert {k: v for k, v in after["council_sessions"][0].items() if k != "action_attempts_json"} == {
        k: v for k, v in before["council_sessions"][0].items() if k != "action_attempts_json"}
