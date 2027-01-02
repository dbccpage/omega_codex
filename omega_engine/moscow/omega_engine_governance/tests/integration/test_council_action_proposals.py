"""Operator-recorded action proposals are retained annotations, not execution."""

import hashlib
import json
import sqlite3
from contextlib import closing

import pytest

from omega_engine_governance.domain.council_deliberation.action_proposal import (
    ActionProposalCommand,
)
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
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
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import (
    test_council_finalization_retries as finalization,
)

COMMAND_FIELDS = ("action_id", "description", "proposed_owner_label", "due_condition", "execution_scope")


@pytest.fixture
def resolved(tmp_path):
    client, config, grants = finalization._host(tmp_path / "actions.sqlite")
    finalization._vote(client, grants)
    assert finalization._finalize(client).status_code == 200
    return client, config, grants


def _body(view, **changes):
    return {
        "request_id": "propose-once", "expected_storage_revision": view["storage_revision"],
        "context_digest": view["context_digest"],
        "source_receipt_digest": view["decree"]["receipt_digest"],
        "action_id": "action-1", "description": "  Inspect the bounded evidence λ.\r\n",
        "proposed_owner_label": "Unverified operator label", "due_condition": "After review",
        "execution_scope": "Proposed local inspection only", **changes,
    }


def _post(client, body, *, query=False):
    return client.post("/api/councils/meetings/action-proposals" if query else http.BASE + "/action-proposals",
                       params={"session_id": http.SID} if query else None, headers=http.HEADERS, json=body)


def _command_hash(body, *, sid=http.SID):
    payload = {"schema": "oegov-action-proposal-command-v1", "session_id": sid, **body}
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()).hexdigest()


def _error(response, code, status=409):
    assert response.status_code == status, response.text
    assert response.json() == {"detail": {"code": code}}


def _forbidden(*args, **kwargs):
    pytest.fail("An annotation reauthenticated, audited, executed, or saved during replay")


def _stored(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        return connection.execute("SELECT action_proposals_json FROM council_sessions WHERE session_id=?",
                                  (http.SID,)).fetchone()[0]


def _write_stored(config, raw):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("UPDATE council_sessions SET action_proposals_json=? WHERE session_id=?", (raw, http.SID))
        connection.commit()


@pytest.mark.parametrize("query", [False, True], ids=["path", "query"])
def test_public_action_proposal_retains_exact_annotation(resolved, monkeypatch, query):
    client, config, grants = resolved
    before, original = http.read(client), finalization._snapshot(config.database_path)
    body = _body(before)
    for grant in grants:
        config.authenticator.revoke(grant.grant_id)
    monkeypatch.setattr(config.authenticator, "verify", _forbidden)
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    response = _post(client, body, query=query)
    assert response.status_code == 200, response.text
    after = http.read(http.client_for(config))
    assert response.json() == after
    wire = {key: value for key, value in body.items() if key != "context_digest"}
    wire.update(sequence=1, command_digest=_command_hash(body))
    assert after["action_proposals"] == {
        "provenance": "OPERATOR_RECORDED", "owner_identity_verification": "UNVERIFIED",
        "entries": [{**wire, "status": "PROPOSED", "acceptance": "NOT_RECORDED",
                     "execution": "NOT_REQUESTED", "authority_effect": "None"}],
    }
    assert json.loads(_stored(config)) == {"schema": "oegov-action-proposals-v1", "session_id": http.SID,
                                         "context_digest": body["context_digest"], "entries": [wire]}
    assert after["storage_revision"] == before["storage_revision"] + 1
    assert {k: v for k, v in after.items() if k not in {"action_proposals", "storage_revision"}} == {
        k: v for k, v in before.items() if k not in {"action_proposals", "storage_revision"}}
    changed = finalization._snapshot(config.database_path)
    assert changed["governance_events"] == original["governance_events"]
    assert changed["governance_outbox"] == original["governance_outbox"]
    for key, value in original["council_sessions"][0].items():
        if key not in {"action_proposals_json", "storage_revision", "updated_at"}:
            assert changed["council_sessions"][0][key] == value


def test_exact_old_request_replays_current_history_without_save(resolved, monkeypatch):
    client, config, _ = resolved
    first = _body(http.read(client))
    assert _post(client, first).status_code == 200
    second = _body(http.read(client), request_id="second", action_id="action-2", description="Another annotation")
    assert _post(client, second).status_code == 200
    current, before = http.read(client), finalization._snapshot(config.database_path)
    monkeypatch.setattr(config.authenticator, "verify", _forbidden)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    replay = _post(http.client_for(config), first, query=True)
    assert replay.status_code == 200 and replay.json() == current
    assert [row["sequence"] for row in current["action_proposals"]["entries"]] == [1, 2]
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("field", [*COMMAND_FIELDS, "expected_storage_revision"])
def test_same_request_changed_payload_is_not_a_replay(resolved, field):
    client, config, _ = resolved
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    before = finalization._snapshot(config.database_path)
    changed = body[field] + 1 if field == "expected_storage_revision" else body[field] + "changed"
    _error(_post(client, {**body, field: changed}), "ACTION_PROPOSAL_REQUEST_CONFLICT")
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("kind,code", [
    ("stale", "SESSION_REVISION_CONFLICT"), ("duplicate-action", "ACTION_PROPOSAL_ID_CONFLICT"),
    ("context", "ACTION_PROPOSAL_CONTEXT_MISMATCH"), ("receipt", "ACTION_PROPOSAL_RECEIPT_MISMATCH"),
])
def test_new_requests_refuse_stale_or_wrong_bindings_without_writes(resolved, kind, code):
    client, config, _ = resolved
    first = _body(http.read(client))
    assert _post(client, first).status_code == 200
    next_body = _body(http.read(client), request_id="next", action_id="action-2")
    changes = {"stale": {"expected_storage_revision": first["expected_storage_revision"]},
               "duplicate-action": {"action_id": first["action_id"]},
               "context": {"context_digest": "a" * 64}, "receipt": {"source_receipt_digest": "b" * 64}}
    before = finalization._snapshot(config.database_path)
    _error(_post(client, {**next_body, **changes[kind]}), code)
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("changes", [{"expected_storage_revision": True}, {"expected_storage_revision": "3"},
                                    {"description": False}, {"status": "EXECUTED"},
                                    {"context_digest": "not-a-digest"}, {"request_id": None}])
def test_wire_contract_rejects_coercions_and_authority_fields(resolved, changes):
    client, config, _ = resolved
    before = finalization._snapshot(config.database_path)
    _error(_post(client, _body(http.read(client), **changes)), "INVALID_DECISION_REQUEST", 422)
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("field,value", [("proposed_owner_label", " \t"), ("description", "\r\n"),
    ("due_condition", " "), ("execution_scope", "\t"), ("proposed_owner_label", "é" * 129),
    ("description", "é" * 4097), ("due_condition", "é" * 2049), ("execution_scope", "é" * 4097)])
def test_semantic_text_contract_counts_utf8_bytes_without_trimming(resolved, field, value):
    client, config, _ = resolved
    before = finalization._snapshot(config.database_path)
    _error(_post(client, _body(http.read(client), **{field: value})), "INVALID_ACTION_PROPOSAL")
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("status", ["active", "no-quorum", "rejected", "vetoed", "unkeyed-resolved"])
def test_only_a_retained_supported_keyed_resolution_is_an_annotation_source(tmp_path, status):
    text = finalization.VETO_MOTION if status == "vetoed" else http.MOTION
    client, config, grants = finalization._host(tmp_path / "source.sqlite", text)
    if status in {"vetoed", "unkeyed-resolved"}:
        finalization._vote(client, grants)
        assert finalization._finalize(client, text, key=None if status == "unkeyed-resolved" else "close").status_code == (
            409 if status == "vetoed" else 200)
    elif status in {"no-quorum", "rejected"}:
        if status == "rejected":
            response = client.post(http.BASE + "/votes", headers=http.HEADERS,
                                   json={"ballots": [http.ballot(grant, "NAY") for grant in grants]})
            assert response.status_code == 200
        response = client.post(http.BASE + ("/rejection" if status == "rejected" else "/no-quorum"),
            headers=http.HEADERS, json={"context_digest": http.read(client)["context_digest"],
                                       "motion_text": text, "request_id": "close"})
        assert response.status_code == 200, response.text
    view = http.read(client)
    body = _body({**view, "decree": {"receipt_digest": "a" * 64}})
    before = finalization._snapshot(config.database_path)
    _error(_post(client, body), "ACTION_PROPOSAL_SOURCE_REQUIRED")
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("headers,status", [({}, 401), ({"Authorization": "Bearer wrong"}, 403)])
def test_new_route_authenticates_before_body_or_store(resolved, monkeypatch, headers, status):
    client, config, _ = resolved
    before = finalization._snapshot(config.database_path)
    monkeypatch.setattr(SqliteSessionStore, "get", _forbidden)
    response = client.post(http.BASE + "/action-proposals", headers=headers, content=b"invalid JSON")
    _error(response, "OPERATOR_CREDENTIAL_REQUIRED" if status == 401 else "OPERATOR_CREDENTIAL_REFUSED", status)
    assert finalization._snapshot(config.database_path) == before


def test_post_write_failure_rolls_back_annotation_and_allows_exact_retry(resolved, monkeypatch):
    client, config, _ = resolved
    body, before = _body(http.read(client)), finalization._snapshot(config.database_path)
    original_save = SqliteSessionStore.save

    def fail_after_real_write(store, session):
        original_save(store, session)
        raise sqlite3.IntegrityError("private injected post-write failure")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fail_after_real_write)
        _error(_post(client, body), "DECISION_STORAGE_UNAVAILABLE", 503)
    assert finalization._snapshot(config.database_path) == before
    assert _post(client, body).status_code == 200
    assert len(http.read(client)["action_proposals"]["entries"]) == 1


def test_two_detached_writers_cannot_replace_the_committed_annotation(resolved):
    client, config, _ = resolved
    body = _body(http.read(client))
    first, second = (SqliteGovernanceUnitOfWork(str(config.database_path)) for _ in range(2))
    try:
        stores = [SqliteSessionStore(first), SqliteSessionStore(second)]
        sessions = [store.get(http.SID) for store in stores]
        for index, session in enumerate(sessions):
            session.record_action_proposal(ActionProposalCommand(**{key: body[key] for key in COMMAND_FIELDS}),
                request_id=f"writer-{index}", expected_storage_revision=body["expected_storage_revision"],
                source_receipt_digest=Digest.sha256(body["source_receipt_digest"]))
        with first:
            stores[0].save(sessions[0])
        winner, before = http.read(client), finalization._snapshot(config.database_path)
        with pytest.raises(DomainInvariantError) as error, second:
            stores[1].save(sessions[1])
        assert error.value.code == "SESSION_REVISION_CONFLICT"
        assert http.read(client) == winner
        assert winner["action_proposals"]["entries"][0]["request_id"] == "writer-0"
        assert finalization._snapshot(config.database_path) == before
    finally:
        first.close()
        second.close()


@pytest.mark.parametrize("mutation", ["sequence-bool", "gap", "text", "digest", "context", "session",
                                    "unknown-field", "future-revision", "wrong-receipt", "duplicate", "duplicate-json"])
def test_corrupt_retained_history_refuses_get_and_exact_retry_without_writes(resolved, mutation):
    client, config, _ = resolved
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    stored = json.loads(_stored(config))
    entry = stored["entries"][0]
    edits = {"sequence-bool": (entry, "sequence", True), "gap": (entry, "sequence", 2),
             "text": (entry, "description", "substituted"), "digest": (entry, "command_digest", "0" * 64),
             "context": (stored, "context_digest", "a" * 64), "session": (stored, "session_id", "foreign"),
             "unknown-field": (entry, "execution", "COMPLETE"),
             "future-revision": (entry, "expected_storage_revision", body["expected_storage_revision"] + 10),
             "wrong-receipt": (entry, "source_receipt_digest", "b" * 64)}
    if mutation in edits:
        target, key, value = edits[mutation]
        target[key] = value
    if mutation in {"future-revision", "wrong-receipt"}:
        entry["command_digest"] = _command_hash({key: entry.get(key, body[key]) for key in body})
    if mutation == "duplicate":
        stored["entries"].append({**entry, "sequence": 2})
    raw = json.dumps(stored, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    if mutation == "duplicate-json":
        raw = raw.replace('"entries":', '"entries":[],"entries":', 1)
    _write_stored(config, raw)
    before = finalization._snapshot(config.database_path)
    _error(client.get(http.BASE + "/decision", headers=http.HEADERS), "INVALID_STORED_ACTION_PROPOSALS", 500)
    _error(_post(client, body), "INVALID_STORED_ACTION_PROPOSALS", 500)
    assert finalization._snapshot(config.database_path) == before


def test_valid_history_cannot_be_transplanted_to_another_resolved_session(resolved):
    client, config, _ = resolved
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    raw = _stored(config)
    other, _, grants = finalization._host(config.database_path, sid="other-session")
    base = "/api/councils/meetings/other-session"
    assert other.post(base + "/votes", headers=http.HEADERS,
                      json={"ballots": [http.ballot(grant) for grant in grants]}).status_code == 200
    assert finalization._finalize(other, sid="other-session").status_code == 200
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("UPDATE council_sessions SET action_proposals_json=? WHERE session_id=?",
                           (raw, "other-session"))
        connection.commit()
    before = finalization._snapshot(config.database_path)
    _error(other.get(base + "/decision", headers=http.HEADERS), "INVALID_STORED_ACTION_PROPOSALS", 500)
    _error(other.post(base + "/action-proposals", headers=http.HEADERS, json=body),
           "INVALID_STORED_ACTION_PROPOSALS", 500)
    assert finalization._snapshot(config.database_path) == before


def test_nullable_column_migration_keeps_legacy_resolution_unannotated(resolved):
    client, config, _ = resolved
    before = http.read(client)
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("ALTER TABLE council_sessions DROP COLUMN action_proposals_json")
        connection.commit()
    assert http.read(http.client_for(config)) == before
    assert _stored(config) is None
    assert before["action_proposals"]["entries"] == []


def test_capacity_refuses_new_annotation_but_preserves_historical_retry(resolved):
    client, config, _ = resolved
    view = http.read(client)
    first = _body(view, request_id="request-0", action_id="action-0")
    for index in range(64):
        body = _body(view, request_id=f"request-{index}", action_id=f"action-{index}")
        response = _post(client, body)
        assert response.status_code == 200, response.text
        view = response.json()
    assert [entry["sequence"] for entry in view["action_proposals"]["entries"]] == list(range(1, 65))
    before = finalization._snapshot(config.database_path)
    _error(_post(client, _body(view, request_id="overflow", action_id="overflow")), "ACTION_PROPOSAL_LIMIT")
    replay = _post(client, first)
    assert replay.status_code == 200 and replay.json() == view
    assert finalization._snapshot(config.database_path) == before
