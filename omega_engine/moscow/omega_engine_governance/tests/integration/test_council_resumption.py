"""Linked no-quorum resumption controls. AuthorityEffect: None."""

import hashlib
import json
import sqlite3
from contextlib import closing
from dataclasses import replace
from fractions import Fraction

import pytest

from omega_engine_governance.domain.council_deliberation.decision import CouncilSeat
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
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
from omega_engine_governance.tests.integration import test_configured_council_start as start
from omega_engine_governance.tests.integration import test_council_decision_http as http

CHILD = "resumed-child"


@pytest.fixture
def resumption_host(tmp_path):
    _, config, command, grant = start.start_host.__wrapped__(tmp_path)
    profile = replace(config.profiles[0], seats=(CouncilSeat("A", Fraction(1)), CouncilSeat("B", Fraction(1))))
    command = {**command, "profile_digest": profile.digest.value}
    context = profile.context_for(command["motion_id"], 1, command["motion_text"], Digest.sha256(command["evidence_digest"]))
    grant = replace(grant, context_digest=context.digest)
    config = replace(config, profiles=(profile,), authenticator=ConfiguredVoteAuthenticator((grant,), clock=lambda: http.NOW))
    return http.client_for(config), config, command, grant


def _post(client, route, body, sid):
    return client.post(start.PREFIX + "/" + route, params={"session_id": sid}, headers=http.HEADERS, json=body)


def _read(client, sid):
    response = client.get(start.PREFIX + "/decision", params={"session_id": sid}, headers=http.HEADERS)
    assert response.status_code == 200, response.text
    return response.json()


def _closed_source(client, command, grant=None):
    created = start.create(client, command)
    assert created.status_code == 201, created.text
    sid, context = command["session_id"], created.json()["context_digest"]
    if grant is not None:
        assert _post(client, "votes", {"ballots": [http.ballot(grant)]}, sid).status_code == 200
        assert _post(client, "observations", {"context_digest": context, "kind": "woland_interjection", "text": "Source only"}, sid).status_code == 200
        assert _post(client, "attendance", {"context_digest": context, "target_type": "SEAT", "target_id": "A",
                                            "presence": "PRESENT", "request_id": "source-present"}, sid).status_code == 200
    response = _post(client, "no-quorum", {"context_digest": context, "motion_text": command["motion_text"],
                                          "request_id": "close-source"}, sid)
    assert response.status_code == 200, response.text
    return response.json()


def _body(command, source, **changes):
    return {"session_id": CHILD, "request_id": "resume-once",
            "profile_id": command["profile_id"], "profile_digest": command["profile_digest"],
            "source_context_digest": source["context_digest"],
            "source_receipt_digest": source["no_quorum_close"]["receipt_digest"], **changes}


def _resume(client, sid, body, *, query=False):
    if query:
        return _post(client, "resume", body, sid)
    return client.post(start.PREFIX + "/" + sid + "/resume", headers=http.HEADERS, json=body)


def _accepted(client, sid, body, **kwargs):
    response = _resume(client, sid, body, **kwargs)
    assert response.status_code == 201, response.text
    return response.json()


def _snapshot(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.row_factory = sqlite3.Row
        return {table: [dict(row) for row in connection.execute(f"SELECT * FROM {table} ORDER BY rowid")]
                for table in ("council_sessions", "governance_events", "governance_outbox")}


def _row(config, sid):
    return next(row for row in _snapshot(config)["council_sessions"] if row["session_id"] == sid)


def _change(config, sid, **changes):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute(f"UPDATE council_sessions SET {', '.join(key + '=?' for key in changes)} WHERE session_id=?",
                           (*changes.values(), sid))
        connection.commit()


def _hash(payload):
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    return hashlib.sha256(raw).hexdigest()


def _link(sid, body, child_context):
    fields = {key: body[key] for key in ("source_context_digest", "source_receipt_digest", "profile_id", "profile_digest", "request_id")}
    fields.update(source_session_id=sid, child_context_digest=child_context)
    command = {"schema": "oegov-resumption-command-v1", "kind": "RESUME_NO_QUORUM",
               "child_session_id": body["session_id"], **fields}
    return {**fields, "command_digest": _hash(command)}


def _refused(response, code, status=409):
    assert response.status_code == status, response.text
    assert response.json() == {"detail": {"code": code}}
    assert response.headers["Cache-Control"] == "no-store"


@pytest.mark.parametrize("query", [False, True])
def test_closed_source_resumes_through_public_route(resumption_host, query):
    client, config, command, grant = resumption_host
    source = _closed_source(client, command, grant)
    old = _row(config, command["session_id"])
    profile = replace(config.profiles[0], roster_revision="roster-2",
                      seats=(CouncilSeat("C", Fraction(1)), CouncilSeat("D", Fraction(1))))
    config.authenticator.revoke(grant.grant_id)
    restarted = http.client_for(replace(config, profiles=(profile,)))
    body = _body(command, source, profile_digest=profile.digest.value)
    result = _accepted(restarted, command["session_id"], body, query=query)
    assert result["status"] == "CONVENED" and result["storage_revision"] == 1
    assert result["topic"] == source["topic"] and result["motion_text"] == command["motion_text"]
    expected_context = {**source["context"], "motion_revision": 2, "roster_revision": "roster-2",
                        "seats": [{"seat_id": seat, "weight": [1, 1], "role": "VOTER", "recused": False} for seat in ("C", "D")]}
    assert result["context"] == expected_context
    expected_link = _link(command["session_id"], body, result["context_digest"])
    assert result["resumption_link"] == expected_link
    assert json.loads(_row(config, CHILD)["resumption_json"]) == {"schema": "oegov-resumption-v1", **expected_link}
    assert result["ballots"] == [] and result["outcome"] == "NO_QUORUM" and result["authority_effect"] == "None"
    assert all(not records for records in result["observations"].values())
    assert result["observation_history"]["entries"] == result["attendance"]["entries"] == []
    assert all(row["presence"] == "UNKNOWN" for row in result["attendance"]["current"])
    assert result["decree"] is result["rejection"] is result["no_quorum_close"] is None
    assert _row(config, command["session_id"]) == old
    before = _snapshot(config)
    assert _read(http.client_for(config), CHILD) == result
    assert _snapshot(config) == before


def test_child_requires_new_scoped_grants_and_link_is_outside_vote_receipt(resumption_host):
    client, config, command, grant = resumption_host
    source = _closed_source(client, command, grant)
    old_source = _row(config, command["session_id"])
    child = _accepted(client, command["session_id"], _body(command, source))
    old_ballot = http.ballot(grant, session_id=CHILD, context_digest=child["context_digest"])
    before = _snapshot(config)
    _refused(_post(client, "votes", {"ballots": [old_ballot]}, CHILD), "VOTE_GRANT_SCOPE_MISMATCH", 403)
    assert _snapshot(config) == before
    grants = tuple(replace(grant, grant_id="child-" + seat, seat_id=seat, principal_id="principal-" + seat,
                           session_id=CHILD, context_digest=Digest.sha256(child["context_digest"])) for seat in ("A", "B"))
    new_client = http.client_for(replace(config, authenticator=ConfiguredVoteAuthenticator(grants, clock=lambda: http.NOW)))
    ballots = [http.ballot(g) for g in grants]
    assert _post(new_client, "votes", {"ballots": ballots}, CHILD).status_code == 200
    final = _post(new_client, "decision", {"motion_text": command["motion_text"]}, CHILD)
    assert final.status_code == 200, final.text
    receipt = {"schema": "oegov-standard-decision-v1", "session_id": CHILD, "context_digest": child["context_digest"],
               "ballots": [{"scheme": "oegov-ballot-hmac-sha256-v1", **ballot} for ballot in ballots],
               "outcome": "SUPPORTED_PROPOSAL", "authority_effect": "None"}
    assert final.json()["decree"]["receipt_digest"] == _hash(receipt)
    assert final.json()["resumption_link"] == child["resumption_link"]
    assert _row(config, command["session_id"]) == old_source


def test_exact_retry_returns_current_closed_child_without_catalog_or_source(resumption_host, monkeypatch):
    client, config, command, grant = resumption_host
    source = _closed_source(client, command, grant)
    body = _body(command, source)
    child = _accepted(client, command["session_id"], body)
    close = _post(client, "no-quorum", {"context_digest": child["context_digest"], "motion_text": command["motion_text"],
                                        "request_id": "child-close"}, CHILD)
    assert close.status_code == 200, close.text
    # Historical linkage is retained evidence; replay deliberately does not require the source to remain available.
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("DELETE FROM council_sessions WHERE session_id=?", (command["session_id"],))
        connection.commit()
    config.authenticator.revoke(grant.grant_id)
    monkeypatch.setattr(SqliteSessionStore, "save", lambda *_: pytest.fail("Replay saved"))
    monkeypatch.setattr(config.authenticator, "verify", lambda *_: pytest.fail("Replay reauthenticated"))
    restarted = http.client_for(replace(config, profiles=()))
    before = _snapshot(config)
    assert _accepted(restarted, command["session_id"], body, query=True) == close.json()
    assert _snapshot(config) == before


@pytest.mark.parametrize("mutation", ["key", "parent", "profile", "receipt"])
def test_existing_child_refuses_any_changed_resumption_binding(resumption_host, mutation):
    client, config, command, _ = resumption_host
    source = _closed_source(client, command)
    body = _body(command, source)
    _accepted(client, command["session_id"], body)
    sid = command["session_id"]
    changes = {"key": {"request_id": "different"}, "profile": {"profile_digest": "0" * 64},
               "receipt": {"source_receipt_digest": "0" * 64}, "parent": {}}
    if mutation == "parent":
        sid = "unavailable-other-source"
    before = _snapshot(config)
    _refused(_resume(http.client_for(replace(config, profiles=())), sid, {**body, **changes[mutation]}), "RESUMPTION_REQUEST_CONFLICT")
    assert _snapshot(config) == before


def test_ordinary_child_collision_and_explicit_branching(resumption_host):
    client, config, command, _ = resumption_host
    source = _closed_source(client, command)
    body = _body(command, source)
    assert start.create(client, {**command, "session_id": CHILD}).status_code == 201
    before = _snapshot(config)
    _refused(_resume(client, command["session_id"], body), "SESSION_ALREADY_EXISTS")
    assert _snapshot(config) == before
    first = _accepted(client, command["session_id"], {**body, "session_id": "branch-a"})
    second = _accepted(client, command["session_id"], {**body, "session_id": "branch-b"})
    assert first["context_digest"] == second["context_digest"]
    assert first["resumption_link"]["request_id"] == second["resumption_link"]["request_id"]
    assert first["resumption_link"]["command_digest"] != second["resumption_link"]["command_digest"]


@pytest.mark.parametrize("mutation,code", [
    ("active", "NO_QUORUM_CLOSURE_REQUIRED"), ("context", "RESUMPTION_SOURCE_MISMATCH"),
    ("receipt", "RESUMPTION_SOURCE_MISMATCH"), ("motion", "SOURCE_MOTION_UNAVAILABLE"),
    ("self", "RESUMPTION_SELF_REFERENCE"), ("missing-profile", "COUNCIL_PROFILE_NOT_FOUND"),
    ("profile-pin", "COUNCIL_PROFILE_CHANGED"),
])
def test_first_resume_requires_historical_source_and_pinned_profile(resumption_host, mutation, code):
    client, config, command, _ = resumption_host
    if mutation == "active":
        source = start.create(client, command).json()
        source["no_quorum_close"] = {"receipt_digest": "0" * 64}
    else:
        source = _closed_source(client, command)
    body = _body(command, source)
    changes = {"context": {"source_context_digest": "0" * 64}, "receipt": {"source_receipt_digest": "0" * 64},
               "self": {"session_id": command["session_id"]}, "missing-profile": {"profile_id": "missing"},
               "profile-pin": {"profile_digest": "0" * 64}}
    body.update(changes.get(mutation, {}))
    if mutation == "motion":
        _change(config, command["session_id"], motion_text=None)
    before = _snapshot(config)
    _refused(_resume(client, command["session_id"], body), code)
    assert _snapshot(config) == before


@pytest.mark.parametrize("field", ["council_id", "contract_digest", "policy_id"])
def test_changed_host_profile_cannot_cross_source_policy_boundary(resumption_host, field):
    client, config, command, _ = resumption_host
    source = _closed_source(client, command)
    profile = replace(config.profiles[0])
    values = {"council_id": "LogosOther", "contract_digest": http.digest("another contract"), "policy_id": "another-policy"}
    # Deliberate host misconfiguration also exercises the policy boundary before context construction.
    object.__setattr__(profile, field, values[field])
    body = _body(command, source, profile_digest=profile.digest.value)
    before = _snapshot(config)
    _refused(_resume(http.client_for(replace(config, profiles=(profile,))), command["session_id"], body), "RESUMPTION_PROFILE_MISMATCH")
    assert _snapshot(config) == before


def test_child_write_failure_rolls_back_all_rows_and_retry_starts_at_one(resumption_host, monkeypatch):
    client, config, command, _ = resumption_host
    source = _closed_source(client, command)
    body, before, save = _body(command, source), _snapshot(config), SqliteSessionStore.save

    def fail_after_save(store, session):
        save(store, session)
        raise DomainInvariantError("INJECTED_WRITE_FAILURE")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fail_after_save)
        _refused(_resume(client, command["session_id"], body), "INJECTED_WRITE_FAILURE")
    assert _snapshot(config) == before
    assert _accepted(client, command["session_id"], body)["storage_revision"] == 1


@pytest.mark.parametrize("query", [False, True])
def test_authentication_precedes_request_parsing_and_storage(resumption_host, monkeypatch, query):
    client, config, command, _ = resumption_host
    monkeypatch.setattr(api, "SqliteGovernanceUnitOfWork", lambda *_: pytest.fail("Unauthorized storage"))
    before = _snapshot(config)
    url = start.PREFIX + ("/resume" if query else "/" + command["session_id"] + "/resume")
    for headers, status, code in (({}, 401, "OPERATOR_CREDENTIAL_REQUIRED"),
                                  ({"Authorization": "Bearer bad"}, 403, "OPERATOR_CREDENTIAL_REFUSED")):
        _refused(client.post(url, params={"session_id": command["session_id"]} if query else None,
                             headers=headers, content=b"{malformed"), code, status)
    assert _snapshot(config) == before


@pytest.mark.parametrize("mutation", ["request-id", "caller-motion"])
def test_request_cannot_omit_key_or_supply_new_motion(resumption_host, mutation):
    client, config, command, _ = resumption_host
    source = _closed_source(client, command)
    body = _body(command, source)
    if mutation == "request-id":
        del body["request_id"]
    else:
        body["motion_text"] = "Caller replacement"
    before = _snapshot(config)
    _refused(_resume(client, command["session_id"], body), "INVALID_DECISION_REQUEST", 422)
    assert _snapshot(config) == before


@pytest.mark.parametrize("mutation", ["command", "child-context", "source-receipt", "duplicate-json", "extra-field"])
def test_corrupt_child_link_refuses_read_and_replay_without_writes(resumption_host, mutation):
    client, config, command, _ = resumption_host
    source = _closed_source(client, command)
    body = _body(command, source)
    _accepted(client, command["session_id"], body)
    link = json.loads(_row(config, CHILD)["resumption_json"])
    fields = {"command": "command_digest", "child-context": "child_context_digest", "source-receipt": "source_receipt_digest"}
    if mutation in fields:
        link[fields[mutation]] = "0" * 64
    if mutation == "extra-field":
        link["invented"] = True
    raw = json.dumps(link)
    if mutation == "duplicate-json":
        raw = raw[:-1] + ',"schema":"oegov-resumption-v1"}'
    _change(config, CHILD, resumption_json=raw)
    before = _snapshot(config)
    _refused(client.get(start.PREFIX + "/decision", params={"session_id": CHILD}, headers=http.HEADERS), "INVALID_STORED_RESUMPTION_LINK", 500)
    _refused(_resume(client, command["session_id"], body), "INVALID_STORED_RESUMPTION_LINK", 500)
    assert _snapshot(config) == before


def test_valid_sibling_link_cannot_be_transplanted_to_another_child(resumption_host):
    client, config, command, _ = resumption_host
    source = _closed_source(client, command)
    body = _body(command, source)
    _accepted(client, command["session_id"], body)
    _accepted(client, command["session_id"], {**body, "session_id": "sibling"})
    _change(config, CHILD, resumption_json=_row(config, "sibling")["resumption_json"])
    before = _snapshot(config)
    _refused(_resume(client, command["session_id"], body), "INVALID_STORED_RESUMPTION_LINK", 500)
    assert _snapshot(config) == before


def test_legacy_column_migration_preserves_source_without_inventing_lineage(resumption_host):
    client, config, command, _ = resumption_host
    source = _closed_source(client, command)
    before = _snapshot(config)
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("ALTER TABLE council_sessions DROP COLUMN resumption_json")
        connection.commit()
    assert _read(http.client_for(config), command["session_id"]) == source
    assert source["resumption_link"] is None
    assert _snapshot(config) == before
