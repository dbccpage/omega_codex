"""Operator-reported attendance custody controls. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
import sqlite3
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from threading import Barrier, Lock

import pytest

from omega_engine_governance.domain.council_deliberation.attendance_report import (
    AttendanceCommand,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.frontend.api import council_decisions as api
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
SUBJECTS = [("SEAT", seat) for seat in ("A", "B", "observer")] + [
    ("INVITED_GUEST", guest)
    for guest in ("blackrod", "woland-retinue", "yeshua-ha-notsri", "god-open-invitation")
]


def _command(context, **changes):
    return {"context_digest": context, "request_id": "attendance-1", "target_type": "SEAT",
            "target_id": "A", "presence": "PRESENT", **changes}


def _post(client, command, *, query=False, sid=http.SID):
    url = "/api/councils/meetings/attendance" if query else f"/api/councils/meetings/{sid}/attendance"
    return client.post(url, params={"session_id": sid} if query else None,
                       headers=http.HEADERS, json=command)


def _accepted(client, command, **options):
    response = _post(client, command, **options)
    assert response.status_code == 200, response.text
    return response.json()


def _refused(response, code, status=409):
    assert response.status_code == status, response.text
    assert response.json() == {"detail": {"code": code}}
    assert response.headers["Cache-Control"] == "no-store"


def _entry(command, sequence, *, sid=http.SID):
    payload = {"schema": "oegov-attendance-command-v1", "session_id": sid,
               "previous_report_sequence": None, "note": "", **command}
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    return {"sequence": sequence, "request_id": command["request_id"],
            **{name: payload[name] for name in ("target_type", "target_id", "presence",
                                               "previous_report_sequence", "note")},
            "command_digest": hashlib.sha256(raw).hexdigest()}


def _current(entries):
    latest = {(row["target_type"], row["target_id"]): row for row in entries}
    return [{"target_type": kind, "target_id": target,
             "presence": latest.get((kind, target), {}).get("presence", "UNKNOWN"),
             "report_sequence": latest.get((kind, target), {}).get("sequence"),
             "note": latest.get((kind, target), {}).get("note")}
            for kind, target in SUBJECTS]


def _snapshot(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.row_factory = sqlite3.Row
        return {table: [dict(row) for row in connection.execute(f"SELECT * FROM {table} ORDER BY rowid")]
                for table in ("council_sessions", "governance_events", "governance_outbox")}


def _raw(config, sid=http.SID):
    rows = _snapshot(config)["council_sessions"]
    return next(row["attendance_json"] for row in rows if row["session_id"] == sid)


def _store_raw(config, raw):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("UPDATE council_sessions SET attendance_json=? WHERE session_id=?",
                           (raw, http.SID))
        connection.commit()


def _forbidden(*args, **kwargs):
    pytest.fail("Attendance used ballot authentication, or replay saved state")


def test_report_is_visible_through_public_route(configured, monkeypatch):
    client, config, _ = configured
    before = http.read(client)
    assert before["attendance"]["current"] == _current([])
    command = _command(before["context_digest"], note=" Literal <tag> Ω\n")
    monkeypatch.setattr(config.authenticator, "verify", _forbidden)
    result = _accepted(client, command)
    expected = [_entry(command, 1)]
    assert result["attendance"] == {
        "provenance": "OPERATOR_REPORTED", "identity_verification": "UNVERIFIED",
        "entries": expected, "current": _current(expected),
    }
    assert json.loads(_raw(config)) == {
        "schema": "oegov-attendance-v1", "guest_vocabulary": "standing-invitations-v1",
        "session_id": http.SID, "context_digest": before["context_digest"], "entries": expected,
    }
    assert result["storage_revision"] == before["storage_revision"] + 1
    assert {k: v for k, v in result.items() if k not in ("attendance", "storage_revision")} == {
        k: v for k, v in before.items() if k not in ("attendance", "storage_revision")
    }
    stored = _snapshot(config)
    assert http.read(http.client_for(config)) == result
    assert _snapshot(config) == stored


def test_interleaved_corrections_preserve_prior_reports_and_replay_current_view(configured):
    client, config, _ = configured
    context = http.read(client)["context_digest"]
    commands = [_command(context),
                _command(context, request_id="guest", target_type="INVITED_GUEST",
                         target_id="woland-retinue", presence="UNKNOWN", note="Not verified"),
                _command(context, request_id="correction", presence="ABSENT",
                         previous_report_sequence=1, note="Correction, exact spacing ")]
    for command in commands:
        result = _accepted(client, command, query=True)
    entries = [_entry(command, i) for i, command in enumerate(commands, 1)]
    assert result["attendance"]["entries"] == entries
    assert result["attendance"]["current"] == _current(entries)
    before = _snapshot(config)
    assert _accepted(http.client_for(config), commands[0]) == result
    # Explicit defaults and omitted defaults denote the same initial command.
    assert _accepted(client, {**commands[0], "previous_report_sequence": None, "note": ""}) == result
    assert _snapshot(config) == before


def test_ballots_do_not_imply_presence_and_reports_do_not_change_decision(configured):
    client, config, grants = configured
    response = client.post(http.BASE + "/votes", headers=http.HEADERS,
                           json={"ballots": [http.ballot(grant) for grant in grants[:2]]})
    assert response.status_code == 200, response.text
    before = response.json()
    assert before["attendance"]["current"] == _current([])
    old_decision = _snapshot(config)["council_sessions"][0]["decision_json"]
    result = _accepted(client, _command(before["context_digest"], presence="ABSENT"))
    assert result["storage_revision"] == before["storage_revision"] + 1
    assert {k: v for k, v in result.items() if k not in ("attendance", "storage_revision")} == {
        k: v for k, v in before.items() if k not in ("attendance", "storage_revision")
    }
    assert _snapshot(config)["council_sessions"][0]["decision_json"] == old_decision
    finalized = client.post(http.BASE + "/decision", headers=http.HEADERS, json={"motion_text": http.MOTION})
    assert finalized.status_code == 200, finalized.text
    decision = json.loads(old_decision)
    receipt = {"schema": "oegov-standard-decision-v1", "session_id": http.SID,
               "context_digest": before["context_digest"], "ballots": decision["ballots"],
               "outcome": "SUPPORTED_PROPOSAL", "authority_effect": "None"}
    raw = json.dumps(receipt, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    assert finalized.json()["decree"]["receipt_digest"] == hashlib.sha256(raw).hexdigest()


@pytest.mark.parametrize("changes,code", [
    ({"note": "changed"}, "ATTENDANCE_REQUEST_CONFLICT"),
    ({"context_digest": "0" * 64}, "ATTENDANCE_CONTEXT_MISMATCH"),
    ({"request_id": "stale"}, "ATTENDANCE_PREDECESSOR_CONFLICT"),
    ({"request_id": "future", "previous_report_sequence": 2}, "ATTENDANCE_PREDECESSOR_CONFLICT"),
    ({"request_id": "foreign", "target_id": "missing"}, "ATTENDANCE_TARGET_UNKNOWN"),
    ({"request_id": "guest", "target_type": "INVITED_GUEST", "target_id": "fictional-person"},
     "ATTENDANCE_TARGET_UNKNOWN"),
])
def test_conflicts_refuse_without_writes(configured, changes, code):
    client, config, _ = configured
    command = _command(http.read(client)["context_digest"])
    _accepted(client, command)
    before = _snapshot(config)
    _refused(_post(client, {**command, **changes}), code)
    assert _snapshot(config) == before


@pytest.mark.parametrize("terminal", ["RESOLVED", "VETOED", "REJECTED"])
def test_terminal_replay_remains_historical_but_new_report_refuses(configured, monkeypatch, terminal):
    client, config, grants = configured
    command = _command(http.read(client)["context_digest"])
    _accepted(client, command)
    _accepted(client, {**command, "request_id": "correction", "previous_report_sequence": 1, "presence": "ABSENT"})
    _terminate(client, config, grants, command["context_digest"], terminal)
    terminal_view = http.read(client)
    assert terminal_view["status"] == terminal
    before = _snapshot(config)
    monkeypatch.setattr(config.authenticator, "verify", _forbidden)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    assert _accepted(http.client_for(config), command) == terminal_view
    _refused(_post(client, {**command, "note": "changed"}), "ATTENDANCE_REQUEST_CONFLICT")
    _refused(_post(client, {**command, "request_id": "new", "previous_report_sequence": 2}), "SESSION_CLOSED")
    assert _snapshot(config) == before


def _terminate(client, config, grants, context, terminal):
    if terminal == "VETOED":
        uow = SqliteGovernanceUnitOfWork(str(config.database_path))
        try:
            CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow).veto_session(http.SID, "Closed")
        finally:
            uow.close()
        return
    choice = "NAY" if terminal == "REJECTED" else "AYE"
    assert client.post(http.BASE + "/votes", headers=http.HEADERS,
                       json={"ballots": [http.ballot(grant, choice) for grant in grants[:2]]}).status_code == 200
    endpoint = "/rejection" if terminal == "REJECTED" else "/decision"
    body = {"motion_text": http.MOTION, "request_id": "close"}
    if terminal == "REJECTED":
        body["context_digest"] = context
    response = client.post(http.BASE + endpoint, headers=http.HEADERS, json=body)
    assert response.status_code == 200, response.text


def test_failed_save_consumes_neither_request_nor_sequence(configured, monkeypatch):
    client, config, _ = configured
    command = _command(http.read(client)["context_digest"])
    before, save = _snapshot(config), SqliteSessionStore.save

    def fail_after_save(store, session):
        save(store, session)
        raise DomainInvariantError("INJECTED_WRITE_FAILURE")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fail_after_save)
        _refused(_post(client, command), "INJECTED_WRITE_FAILURE")
    assert _snapshot(config) == before
    assert _accepted(client, command)["attendance"]["entries"] == [_entry(command, 1)]


@pytest.mark.parametrize("query", [False, True])
def test_authentication_precedes_malformed_body_and_database_access(configured, monkeypatch, query):
    client, config, _ = configured
    before = _snapshot(config)
    monkeypatch.setattr(api, "SqliteGovernanceUnitOfWork", _forbidden)
    url = "/api/councils/meetings/attendance" if query else http.BASE + "/attendance"
    _refused(client.post(url, params={"session_id": http.SID} if query else None, content=b"{bad"),
             "OPERATOR_CREDENTIAL_REQUIRED", 401)
    assert _snapshot(config) == before


@pytest.mark.parametrize("changes,status,code", [
    ({"previous_report_sequence": True}, 422, "INVALID_DECISION_REQUEST"),
    ({"presence": "VERIFIED"}, 422, "INVALID_DECISION_REQUEST"),
    ({"note": "Ω" * 4097}, 409, "INVALID_ATTENDANCE_NOTE"),
    ({"request_id": None}, 422, "INVALID_DECISION_REQUEST"),
])
def test_request_fields_are_strict(configured, changes, status, code):
    client, config, _ = configured
    before = _snapshot(config)
    response = _post(client, _command(http.read(client)["context_digest"], **changes))
    _refused(response, code, status)
    assert _snapshot(config) == before


@pytest.mark.parametrize("mutation", ["gap", "boolean-sequence", "duplicate-request", "predecessor",
                                      "note", "context", "guest-vocabulary", "duplicate-json"])
def test_corrupt_history_refuses_read_and_retry_without_writes(configured, mutation):
    client, config, _ = configured
    command = _command(http.read(client)["context_digest"])
    _accepted(client, command)
    _accepted(client, {**command, "request_id": "correction", "previous_report_sequence": 1, "presence": "ABSENT"})
    envelope = json.loads(_raw(config))
    mutations = {
        "gap": lambda: envelope["entries"][1].update(sequence=3),
        "boolean-sequence": lambda: envelope["entries"][0].update(sequence=True),
        "duplicate-request": lambda: envelope["entries"][1].update(request_id="attendance-1"),
        "predecessor": lambda: envelope["entries"][1].update(previous_report_sequence=None),
        "note": lambda: envelope["entries"][0].update(note="Altered after recording"),
        "context": lambda: envelope.update(context_digest="0" * 64),
        "guest-vocabulary": lambda: envelope.update(guest_vocabulary="invented-guests"),
        "duplicate-json": lambda: None,
    }
    mutations[mutation]()
    if mutation in ("predecessor", "duplicate-request"):
        changed = {k: v for k, v in envelope["entries"][1].items() if k not in ("sequence", "command_digest")}
        envelope["entries"][1] = _entry({"context_digest": command["context_digest"], **changed}, 2)
    raw = json.dumps(envelope)
    if mutation == "duplicate-json":
        raw = raw[:-1] + ',"schema":"oegov-attendance-v1"}'
    _store_raw(config, raw)
    before = _snapshot(config)
    _refused(client.get(http.BASE + "/decision", headers=http.HEADERS), "INVALID_STORED_ATTENDANCE", 500)
    _refused(_post(client, command), "INVALID_STORED_ATTENDANCE", 500)
    assert _snapshot(config) == before


def test_valid_history_cannot_be_transplanted_between_sessions(configured):
    client, config, _ = configured
    context = http.read(client)["context_digest"]
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        original = store.get(http.SID)
        CouncilDeliberationWorkflow(store, uow).convene_session(
            "LogosTechne", "Other session", "donor", context=original.decision.context,
        )
    finally:
        uow.close()
    command = _command(context)
    _accepted(client, command, query=True, sid="donor")
    _store_raw(config, _raw(config, "donor"))
    before = _snapshot(config)
    _refused(_post(client, command), "INVALID_STORED_ATTENDANCE", 500)
    assert _snapshot(config) == before


def test_additive_migration_does_not_invent_attendance(configured):
    client, config, _ = configured
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("ALTER TABLE council_sessions DROP COLUMN attendance_json")
        connection.commit()
    before = _snapshot(config)
    restored = http.read(client)
    assert restored["attendance"]["entries"] == []
    assert restored["attendance"]["current"] == _current([])
    after = _snapshot(config)
    for row in after["council_sessions"]:
        assert row.pop("attendance_json") is None
    assert after == before


def test_two_preinitialized_writers_cannot_both_replace_same_predecessor(configured):
    client, config, _ = configured
    context = http.read(client)["context_digest"]
    ready, initialize = Barrier(2), Lock()

    def submit(index):
        uow = SqliteGovernanceUnitOfWork(str(config.database_path))
        try:
            with initialize:
                uow.connection
            ready.wait(timeout=10)
            workflow = CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow)
            try:
                workflow.record_attendance(http.SID, Digest.sha256(context),
                                           AttendanceCommand(target_type="SEAT", target_id="A", presence="PRESENT"),
                                           request_id=f"writer-{index}")
                return "accepted"
            except DomainInvariantError as error:
                return error.code
        finally:
            uow.close()

    with ThreadPoolExecutor(max_workers=2) as pool:
        assert sorted(pool.map(submit, (0, 1))) == ["ATTENDANCE_PREDECESSOR_CONFLICT", "accepted"]
    restored = http.read(http.client_for(config))["attendance"]
    assert len(restored["entries"]) == 1
    winner = restored["entries"][0]
    assert winner == _entry(_command(context, request_id=winner["request_id"]), 1)
    correction = _command(context, request_id="after-race", previous_report_sequence=1, presence="ABSENT")
    assert _accepted(client, correction)["attendance"]["entries"] == [winner, _entry(correction, 2)]
