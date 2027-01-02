"""Council review records bind a separate finalized decision to retained action evidence."""

import hashlib
import hmac
import json
import sqlite3
from contextlib import closing
from dataclasses import replace
from datetime import timedelta
from fractions import Fraction

import pytest

from omega_engine_governance.domain.council_deliberation.action_review import ActionReviewCommand
from omega_engine_governance.domain.council_deliberation.council_profile import CouncilProfile
from omega_engine_governance.domain.council_deliberation.decision import CouncilSeat
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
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
from omega_engine_governance.tests.integration import test_council_action_attempts as attempts
from omega_engine_governance.tests.integration import test_council_action_owner_responses as owners
from omega_engine_governance.tests.integration import test_council_action_proposals as actions
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import (
    test_council_finalization_retries as finalization,
)

halt_host = attempts.halt_host
PREFIX = "/api/councils/meetings"
REVIEW_KEY = b"review-test-only-signing-key-123456"
COMMAND_FIELDS = ("action_id", "attempt_record_digest", "disposition", "reason", "previous_review_digest",
                  "review_session_id", "review_context_digest", "review_receipt_digest", "expected_review_revision")


def _canonical(payload):
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def _hash(payload):
    return hashlib.sha256(_canonical(payload)).hexdigest()


def _motion(view, *, disposition="CLOSE", reason="Bounded evidence reviewed.", previous=None, **changes):
    proposal = view["action_proposals"]["entries"][0]
    attempt = view["action_attempts"]["entries"][-1]
    return {"schema": "oegov-action-review-motion-v1", "source_session_id": view["session_id"],
        "source_context_digest": view["context_digest"], "source_receipt_digest": view["decree"]["receipt_digest"],
        "action_id": proposal["action_id"], "proposal_command_digest": proposal["command_digest"],
        "owner_response_digest": proposal["owner_response"]["response_digest"],
        "attempt_record_digest": attempt["record_digest"], "previous_review_digest": previous,
        "disposition": disposition, "reason": reason, **changes}


def _review(case, *, sid="independent-review", motion=None, text=None, principal="independent-reviewer",
            council=None, contract=None, phase="resolved", keyed=True, evidence=None):
    source = http.read(case.client)
    payload = _motion(source) if motion is None else motion
    text = _canonical(payload).decode() if text is None else text
    evidence = payload["attempt_record_digest"] if evidence is None else evidence
    profile = CouncilProfile("review-profile", council or source["context"]["council_id"], "review-roster",
        (CouncilSeat("review-seat", Fraction(1)),), Digest.sha256(contract or source["context"]["contract_digest"]))
    context = profile.context_for("review-motion", 1, text, Digest.sha256(evidence))
    grant = SeatGrant("review-grant", principal, "review-seat", sid, context.digest,
                      http.NOW + timedelta(hours=1), REVIEW_KEY)
    auth = ConfiguredVoteAuthenticator((grant,), clock=lambda: http.NOW)
    config = replace(case.config, profiles=(profile,), authenticator=auth)
    client = http.client_for(config)
    creation = {"profile_id": profile.profile_id, "profile_digest": profile.digest.value,
        "session_id": sid, "topic": "Separate council review", "motion_id": "review-motion", "motion_revision": 1,
        "motion_text": text, "evidence_digest": evidence}
    response = client.post(PREFIX + "/configured", headers=http.HEADERS, json=creation)
    assert response.status_code == 201, response.text
    params = {"session_id": sid}
    if phase == "active":
        return response.json(), config
    if phase == "no-quorum":
        closed = client.post(PREFIX + "/no-quorum", params=params, headers=http.HEADERS,
            json={"motion_text": text, "context_digest": context.digest.value, "request_id": "close-review"})
        assert closed.status_code == 200, closed.text
        return closed.json(), config
    vote = client.post(PREFIX + "/votes", params=params, headers=http.HEADERS,
                       json={"ballots": [http.ballot(grant, "NAY" if phase == "rejected" else "AYE")]})
    assert vote.status_code == 200, vote.text
    command = {"motion_text": text, **({"request_id": "finalize-review"} if keyed else {})}
    if phase == "rejected":
        command["context_digest"] = context.digest.value
    finalized = client.post(PREFIX + ("/rejection" if phase == "rejected" else "/decision"), params=params,
                            headers=http.HEADERS, json=command)
    assert finalized.status_code == 200, finalized.text
    return finalized.json(), config


@pytest.fixture
def case(halt_host):
    case = attempts._case(halt_host)
    attempts._execute(case)
    captured = attempts._post(case, attempts._body(case))
    assert captured.status_code == 200, captured.text
    case.captured = captured.json()
    return case


def _body(case, review, **changes):
    motion = json.loads(review["motion_text"])
    return {"request_id": "review-once", "expected_storage_revision": case.captured["storage_revision"],
        "context_digest": case.captured["context_digest"], "action_id": motion["action_id"],
        "attempt_record_digest": motion["attempt_record_digest"], "disposition": motion["disposition"],
        "reason": motion["reason"], "previous_review_digest": motion["previous_review_digest"],
        "review_session_id": review["session_id"], "review_context_digest": review["context_digest"],
        "review_receipt_digest": review["decree"]["receipt_digest"] if review["decree"] else "a" * 64,
        "expected_review_revision": review["storage_revision"], **changes}


def _post(case, body, *, query=False, client=None):
    return (client or case.client).post(PREFIX + "/action-reviews" if query else http.BASE + "/action-reviews",
        params={"session_id": http.SID} if query else None, headers=http.HEADERS, json=body)


def _stored(case):
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        return connection.execute("SELECT action_reviews_json FROM council_sessions WHERE session_id=?", (http.SID,)).fetchone()[0]


def _write_stored(case, raw):
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        connection.execute("UPDATE council_sessions SET action_reviews_json=? WHERE session_id=?", (raw, http.SID))
        connection.commit()


def _forbidden(*args, **kwargs):
    pytest.fail("Council review admission must not reauthenticate, dispatch or modify unrelated retained history")


def _snapshot_oracle(review):
    ballot = {"scheme": "oegov-ballot-hmac-sha256-v1", "session_id": review["session_id"],
        "context_digest": review["context_digest"], "principal_id": "independent-reviewer",
        "seat_id": "review-seat", "grant_id": "review-grant", "choice": "AYE"}
    ballot["signature"] = hmac.new(REVIEW_KEY, _canonical(ballot), hashlib.sha256).hexdigest()
    assert review["ballots"] == [{"seat_id": "review-seat", "principal_id": "independent-reviewer", "choice": "AYE"}]
    receipt = _hash({"schema": "oegov-standard-decision-v1", "session_id": review["session_id"],
        "context_digest": review["context_digest"], "ballots": [ballot],
        "outcome": "SUPPORTED_PROPOSAL", "authority_effect": "None"})
    assert receipt == review["decree"]["receipt_digest"]
    return {"session_id": review["session_id"], "storage_revision": review["storage_revision"],
        "decision": {"context": review["context"], "context_digest": review["context_digest"], "ballots": [ballot]},
        "motion_text": review["motion_text"], "finalization_request": {"request_id": "finalize-review", "command_digest": _hash({
            "schema": "oegov-finalization-command-v1", "request_id": "finalize-review", "session_id": review["session_id"],
            "context_digest": review["context_digest"], "motion_digest": hashlib.sha256(review["motion_text"].encode()).hexdigest()})},
        "receipt_digest": receipt, "authority_effect": "None"}


@pytest.mark.parametrize("query", [False, True], ids=["path", "query"])
def test_public_review_binds_separately_finalized_council_decision(case, monkeypatch, query):
    review, config = _review(case)
    body = _body(case, review)
    before, effects = finalization._snapshot(case.host.governance_path), attempts._snapshot(case)[1:]
    for auth in (case.config.authenticator, config.authenticator):
        monkeypatch.setattr(auth, "verify", _forbidden)
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    monkeypatch.setattr(case.host.control, "cancel", _forbidden)
    monkeypatch.setattr(case.host.incidents, "get", _forbidden)
    monkeypatch.setattr(case.readback, "read", _forbidden)
    response = _post(case, body, query=query)
    assert response.status_code == 200, response.text
    reopened = http.read(http.client_for(case.config))
    assert reopened == response.json()
    record = {"sequence": 1, "request_id": body["request_id"], "expected_storage_revision": body["expected_storage_revision"],
        "command": {field: body[field] for field in COMMAND_FIELDS}, "command_digest": _hash({
            "schema": "oegov-action-review-command-v1", "session_id": http.SID, **body}),
        "review_snapshot": _snapshot_oracle(review)}
    record["record_digest"] = _hash({"schema": "oegov-action-review-record-v1", "session_id": http.SID,
                                    "context_digest": body["context_digest"], **record})
    assert reopened["action_reviews"] == {"provenance": "RETAINED_COUNCIL_DECISION", "authority_effect": "None", "entries": [record]}
    assert json.loads(_stored(case)) == {"schema": "oegov-action-reviews-v1", "session_id": http.SID,
                                      "context_digest": body["context_digest"], "entries": [record]}
    assert reopened["action_proposals"]["entries"] == [{**case.captured["action_proposals"]["entries"][0],
                                                      "review": "CLOSED", "review_record_digest": record["record_digest"]}]
    assert reopened["storage_revision"] == case.captured["storage_revision"] + 1
    assert {k: v for k, v in reopened.items() if k not in {"action_reviews", "action_proposals", "storage_revision"}} == {
        k: v for k, v in case.captured.items() if k not in {"action_reviews", "action_proposals", "storage_revision"}}
    after = finalization._snapshot(case.host.governance_path)
    assert after["governance_events"] == before["governance_events"]
    assert after["governance_outbox"] == before["governance_outbox"]
    for old, new in zip(before["council_sessions"], after["council_sessions"], strict=True):
        ignored = {"action_reviews_json", "storage_revision", "updated_at"} if old["session_id"] == http.SID else set()
        assert {k: v for k, v in new.items() if k not in ignored} == {k: v for k, v in old.items() if k not in ignored}
    assert attempts._snapshot(case)[1:] == effects


def test_closed_action_blocks_new_captures_and_reviews_but_old_requests_replay_without_dependencies(case, monkeypatch):
    review, _ = _review(case)
    body = _body(case, review)
    accepted = _post(case, body)
    assert accepted.status_code == 200, accepted.text
    retained, before = accepted.json(), attempts._snapshot(case)
    empty_auth = ConfiguredVoteAuthenticator((), clock=lambda: http.NOW)
    monkeypatch.setattr(empty_auth, "verify", _forbidden)
    client = http.client_for(replace(case.config, authenticator=empty_auth, owner_response_authenticator=None,
                                    action_attempt_reader=None, action_attempt_readback=None, profiles=()))
    get = SqliteSessionStore.get

    def source_only(store, sid):
        assert sid == http.SID, "Historical replay must not reload the review session"
        return get(store, sid)

    monkeypatch.setattr(SqliteSessionStore, "get", source_only)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    assert _post(case, body, client=client).json() == retained
    assert attempts._post(case, attempts._body(case), client=client).json() == retained
    actions._error(_post(case, {**body, "reason": "Changed reason"}, client=client), "ACTION_REVIEW_REQUEST_CONFLICT")
    actions._error(_post(case, {**body, "request_id": "new-review", "expected_storage_revision": retained["storage_revision"]},
                         client=client), "ACTION_REVIEW_CLOSED")
    actions._error(attempts._post(case, attempts._body(case, retained, request_id="new-capture"), client=client),
                   "ACTION_REVIEW_CLOSED")
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("phase,keyed", [("active", True), ("no-quorum", True), ("rejected", True), ("resolved", False)])
def test_only_keyed_supported_resolved_review_is_eligible(case, phase, keyed):
    review, _ = _review(case, phase=phase, keyed=keyed)
    before = attempts._snapshot(case)
    actions._error(_post(case, _body(case, review)), "INVALID_ACTION_REVIEW_SNAPSHOT")
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("option", [{"council": "OtherCouncil"}, {"contract": "b" * 64}])
def test_separately_valid_but_different_council_or_contract_cannot_review_source(case, option):
    review, _ = _review(case, **option)
    before = attempts._snapshot(case)
    actions._error(_post(case, _body(case, review)), "ACTION_REVIEW_SNAPSHOT_MISMATCH")
    assert attempts._snapshot(case) == before


def test_accepting_owner_cannot_supply_the_review_ballot(case):
    review, _ = _review(case, principal=case.owner_body["principal_id"])
    before = attempts._snapshot(case)
    actions._error(_post(case, _body(case, review)), "ACTION_REVIEW_PRINCIPAL_CONFLICT")
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("mutation", ["source", "receipt", "proposal", "extra", "format", "disposition", "reason"])
def test_exact_structured_motion_is_required_even_when_review_is_authentically_supported(case, mutation):
    payload = _motion(case.captured)
    changes = {"source": {"source_session_id": "foreign-source"}, "receipt": {"source_receipt_digest": "b" * 64},
               "proposal": {"proposal_command_digest": "b" * 64}, "extra": {"extra": "unadmitted"},
               "disposition": {"disposition": "DEFER"}, "reason": {"reason": "Different council rationale."}}
    altered = {**payload, **changes.get(mutation, {})}
    text = json.dumps(altered, sort_keys=True, indent=2) if mutation == "format" else _canonical(altered).decode()
    review, _ = _review(case, text=text)
    body = _body(case, review, disposition=payload["disposition"], reason=payload["reason"])
    before = attempts._snapshot(case)
    actions._error(_post(case, body), "ACTION_REVIEW_MOTION_MISMATCH")
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("field,value,code", [
    ("context_digest", "b" * 64, "ACTION_REVIEW_CONTEXT_MISMATCH"),
    ("action_id", "absent-action", "ACTION_REVIEW_SOURCE_REQUIRED"),
    ("attempt_record_digest", "b" * 64, "ACTION_REVIEW_ATTEMPT_MISMATCH"),
    ("previous_review_digest", "b" * 64, "ACTION_REVIEW_PREDECESSOR_CONFLICT"),
    ("review_session_id", "missing-review", "ACTION_REVIEW_SESSION_NOT_FOUND"),
    ("review_context_digest", "b" * 64, "ACTION_REVIEW_SNAPSHOT_MISMATCH"),
    ("review_receipt_digest", "b" * 64, "ACTION_REVIEW_SNAPSHOT_MISMATCH"),
    ("expected_review_revision", 1, "ACTION_REVIEW_SNAPSHOT_MISMATCH"),
    ("expected_storage_revision", 1, "SESSION_REVISION_CONFLICT"),
])
def test_source_predecessor_and_review_pins_refuse_without_writes(case, field, value, code):
    review, _ = _review(case)
    before = attempts._snapshot(case)
    actions._error(_post(case, _body(case, review, **{field: value})), code)
    assert attempts._snapshot(case) == before


def test_review_evidence_pin_must_equal_selected_attempt_record(case):
    review, _ = _review(case, evidence="b" * 64)
    before = attempts._snapshot(case)
    actions._error(_post(case, _body(case, review)), "ACTION_REVIEW_MOTION_MISMATCH")
    assert attempts._snapshot(case) == before


def test_selected_attempt_must_be_latest_at_the_requested_source_revision(case):
    review, _ = _review(case)
    old_body = _body(case, review)
    later = attempts._post(case, attempts._body(case, case.captured, request_id="capture-later"))
    assert later.status_code == 200, later.text
    before = attempts._snapshot(case)
    actions._error(_post(case, {**old_body, "expected_storage_revision": later.json()["storage_revision"]}),
                   "ACTION_REVIEW_ATTEMPT_MISMATCH")
    assert attempts._snapshot(case) == before


def test_unrelated_source_write_preserves_winner_and_refuses_stale_review(case):
    review, _ = _review(case)
    body = _body(case, review)
    response = actions._post(case.client, actions._body(http.read(case.client), action_id="other-action", request_id="other-proposal"))
    assert response.status_code == 200, response.text
    winner = attempts._snapshot(case)
    actions._error(_post(case, body), "SESSION_REVISION_CONFLICT")
    assert attempts._snapshot(case) == winner


def test_close_requires_observed_result_and_defer_preserves_future_capture_and_annotation(halt_host):
    case = attempts._case(halt_host)
    attempts._reserve(case)
    captured = attempts._post(case, attempts._body(case))
    assert captured.status_code == 200, captured.text
    case.captured = captured.json()
    close, _ = _review(case, sid="premature-close")
    before = attempts._snapshot(case)
    actions._error(_post(case, _body(case, close)), "ACTION_REVIEW_CLOSE_REQUIRES_OBSERVATION")
    assert attempts._snapshot(case) == before
    motion = _motion(case.captured, disposition="DEFER", reason="Await later bounded evidence.")
    review, _ = _review(case, sid="defer-review", motion=motion)
    first_body = _body(case, review)
    deferred = _post(case, first_body)
    assert deferred.status_code == 200, deferred.text
    original = deferred.json()["action_reviews"]["entries"][0]
    assert deferred.json()["action_proposals"]["entries"][0]["review"] == "DEFERRED"
    case.host.control.cancel(case.request)
    captured = attempts._post(case, attempts._body(case, deferred.json(), request_id="later-capture"))
    assert captured.status_code == 200, captured.text
    proposed = actions._post(case.client, actions._body(captured.json(), action_id="second-action", request_id="second-proposal"))
    assert proposed.status_code == 200, proposed.text
    second = proposed.json()["action_proposals"]["entries"][1]
    grant = owners.OwnerResponseGrant("second-owner", "another-owner", http.SID,
        Digest.sha256(proposed.json()["context_digest"]), second["action_id"], Digest.sha256(second["command_digest"]),
        http.NOW + timedelta(hours=1), owners.KEY)
    auth = owners.ConfiguredActionOwnerResponseAuthenticator((grant,), clock=lambda: http.NOW)
    config = replace(case.config, owner_response_authenticator=auth)
    owner = owners._body(proposed.json(), action_id=second["action_id"], proposal_command_digest=second["command_digest"],
                        principal_id=grant.principal_id, grant_id=grant.grant_id, request_id="second-response")
    accepted = owners._post(http.client_for(config), owner)
    assert accepted.status_code == 200, accepted.text
    case.captured = accepted.json()
    motion = _motion(case.captured, previous=original["record_digest"])
    review, _ = _review(case, sid="later-close-review", motion=motion)
    closed = _post(case, _body(case, review, request_id="later-review"))
    assert closed.status_code == 200, closed.text
    assert closed.json()["action_reviews"]["entries"][0] == original
    assert len(closed.json()["action_reviews"]["entries"]) == 2
    assert closed.json()["action_proposals"]["entries"][0]["review"] == "CLOSED"
    before = attempts._snapshot(case)
    assert _post(case, first_body).json() == closed.json()
    assert attempts._snapshot(case) == before


def test_postwrite_fault_rolls_back_review_and_allows_unchanged_retry(case, monkeypatch):
    review, _ = _review(case)
    body, before, save = _body(case, review), attempts._snapshot(case), SqliteSessionStore.save

    def failed_save(store, session):
        save(store, session)
        raise sqlite3.OperationalError("private review persistence fault")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", failed_save)
        response = _post(case, body)
        actions._error(response, "DECISION_STORAGE_UNAVAILABLE", 503)
        assert "private" not in response.text
    assert attempts._snapshot(case) == before
    assert _post(case, body).status_code == 200


def test_escaped_lone_surrogate_reason_is_a_typed_refusal_without_writes(case):
    review, _ = _review(case)
    before = attempts._snapshot(case)
    response = case.client.post(http.BASE + "/action-reviews", headers={**http.HEADERS, "Content-Type": "application/json"},
        content=json.dumps(_body(case, review, reason="\ud800"), ensure_ascii=True))
    actions._error(response, "INVALID_DECISION_REQUEST", 422)
    assert attempts._snapshot(case) == before


def test_direct_command_lone_surrogate_is_a_domain_refusal():
    digest = Digest.sha256("a" * 64)
    with pytest.raises(DomainInvariantError) as refusal:
        ActionReviewCommand("action-1", digest, "CLOSE", "\ud800", None, "review-1", digest, digest, 1)
    assert refusal.value.code == "INVALID_ACTION_REVIEW"


@pytest.mark.parametrize("mutation", ["session", "context", "sequence-bool", "disposition", "revision",
                                     "snapshot-ballot", "snapshot-session", "duplicate-key"])
def test_canonical_retained_corruption_refuses_get_and_exact_retry_without_writes(case, mutation):
    review, _ = _review(case)
    body = _body(case, review)
    assert _post(case, body).status_code == 200
    stored = json.loads(_stored(case))
    record = stored["entries"][0]
    if mutation in {"session", "context"}:
        stored["session_id" if mutation == "session" else "context_digest"] = "foreign" if mutation == "session" else "b" * 64
    elif mutation == "sequence-bool":
        record["sequence"] = True
    elif mutation == "disposition":
        record["command"]["disposition"] = "DEFER"
    elif mutation == "revision":
        record["expected_storage_revision"] = 1
    elif mutation == "snapshot-ballot":
        record["review_snapshot"]["decision"]["ballots"][0]["signature"] = "0" * 64
    elif mutation == "snapshot-session":
        record["review_snapshot"]["session_id"] = "foreign-review"
    # Rehash envelopes so semantic probes cannot fail merely because the outer hash was stale.
    record["command_digest"] = _hash({"schema": "oegov-action-review-command-v1", "session_id": http.SID,
        "context_digest": body["context_digest"], "request_id": record["request_id"],
        "expected_storage_revision": record["expected_storage_revision"], **record["command"]})
    record["record_digest"] = _hash({"schema": "oegov-action-review-record-v1", "session_id": http.SID,
        "context_digest": body["context_digest"], **{k: v for k, v in record.items() if k != "record_digest"}})
    raw = _canonical(stored).decode()
    if mutation == "duplicate-key":
        raw = raw.replace('"entries":', '"entries":[],"entries":', 1)
    _write_stored(case, raw)
    before = attempts._snapshot(case)
    actions._error(case.client.get(http.BASE + "/decision", headers=http.HEADERS), "INVALID_STORED_ACTION_REVIEWS", 500)
    actions._error(_post(case, body), "INVALID_STORED_ACTION_REVIEWS", 500)
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("change", [{"expected_review_revision": True}, {"expected_storage_revision": "7"},
                                  {"disposition": "EXECUTE"}, {"authority_effect": "Granted"}])
def test_strict_wire_refuses_coercion_or_caller_authority(case, change):
    review, _ = _review(case)
    before = attempts._snapshot(case)
    actions._error(_post(case, _body(case, review, **change)), "INVALID_DECISION_REQUEST", 422)
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("count,status", [(2048, 200), (2049, 409)])
def test_reason_limit_counts_utf8_bytes_and_preserves_exact_reason(case, count, status):
    reason = "é" * count
    review, _ = _review(case, motion=_motion(case.captured, reason=reason))
    before = attempts._snapshot(case)
    response = _post(case, _body(case, review))
    assert response.status_code == status, response.text
    if status == 200:
        assert response.json()["action_reviews"]["entries"][0]["command"]["reason"] == reason
    else:
        actions._error(response, "INVALID_ACTION_REVIEW")
        assert attempts._snapshot(case) == before


def test_nullable_additive_migration_preserves_source_without_inventing_review(case):
    before = finalization._snapshot(case.host.governance_path)
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        connection.execute("ALTER TABLE council_sessions DROP COLUMN action_reviews_json")
        connection.commit()
    uow = SqliteGovernanceUnitOfWork(str(case.host.governance_path))
    try:
        with uow:
            assert SqliteSessionStore(uow).get(http.SID).action_reviews == ()
    finally:
        uow.close()
    assert http.read(case.client)["action_reviews"] == {"provenance": "RETAINED_COUNCIL_DECISION",
                                                      "authority_effect": "None", "entries": []}
    after = finalization._snapshot(case.host.governance_path)
    assert after["governance_events"] == before["governance_events"]
    assert after["governance_outbox"] == before["governance_outbox"]
    assert {k: v for k, v in after["council_sessions"][0].items() if k != "action_reviews_json"} == {
        k: v for k, v in before["council_sessions"][0].items() if k != "action_reviews_json"}
