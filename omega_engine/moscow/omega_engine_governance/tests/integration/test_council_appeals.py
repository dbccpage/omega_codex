"""Council appeals retain their source and create independently voted child sessions."""

import hashlib
import json
import sqlite3
from contextlib import closing
from copy import deepcopy
from dataclasses import replace
from datetime import timedelta
from fractions import Fraction
from types import SimpleNamespace

import pytest

from omega_engine_governance.domain.council_deliberation.council_jurisdiction import (
    CouncilJurisdiction,
    CouncilJurisdictionNode,
    CouncilRoute,
)
from omega_engine_governance.domain.council_deliberation.council_profile import CouncilProfile
from omega_engine_governance.domain.council_deliberation.decision import CouncilSeat, SignedBallot
from omega_engine_governance.domain.council_deliberation.decision_verification import (
    verify_bound_council_decision,
)
from omega_engine_governance.domain.council_deliberation.resolution_decree import ResolutionDecree
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.swarm_control.council_vote_choice import CouncilVoteChoice
from omega_engine_governance.infrastructure.council_deliberation.configured_council_statement_authenticator import (
    ConfiguredCouncilStatementAuthenticator,
    StatementGrant,
)
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import test_configured_council_start as start
from omega_engine_governance.tests.integration import (
    test_council_attributed_statements as statements,
)
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import test_council_fixture_observations as fixtures
from omega_engine_governance.tests.integration import test_council_jurisdiction as jurisdiction

start_host = start.start_host
fixture_host = fixtures.fixture_host
NEW_EVIDENCE = "Exact new evidence λ\r\nDo not omit this premise.\r"
REASON = "Review the retained dissent without silently changing its bytes."


def _graph():
    return CouncilJurisdiction("appeal-topology-1", "LOCAL_CHANGE", (
        CouncilJurisdictionNode("LogosTechne", ("Parent",), ("LOCAL_CHANGE",), ("GLOBAL_CHANGE",)),
        CouncilJurisdictionNode("Parent", ("Root",), ("LOCAL_CHANGE",)),
        CouncilJurisdictionNode("Peer", (), ("LOCAL_CHANGE",)),
        CouncilJurisdictionNode("Root", (), ("LOCAL_CHANGE",))), (
        CouncilRoute("LogosTechne", "Parent", "ESCALATION"), CouncilRoute("LogosTechne", "Peer", "PEER_REVIEW"),
        CouncilRoute("Parent", "Root", "ESCALATION")))


def _hash(payload):
    return hashlib.sha256(_canonical(payload).encode()).hexdigest()


def _canonical(payload):
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _post(client, sid, operation, body, *, query=True):
    return client.post(start.PREFIX + "/" + operation if query else f"{start.PREFIX}/{sid}/{operation}",
        params={"session_id": sid} if query else None, headers=http.HEADERS, json=body)


def _read(client, sid):
    response = client.get(start.PREFIX + "/decision", params={"session_id": sid}, headers=http.HEADERS)
    assert response.status_code == 200, response.text
    return response.json()


def _error(response, code, status=409):
    assert response.status_code == status, response.text
    assert response.json() == {"detail": {"code": code}}


def _forbidden(*args, **kwargs):
    pytest.fail("Appeal replay read unavailable source/configuration or changed retained state")


def _case(original, *, phase="resolved", graph=None, retained=True):
    _, config, command, grant = original
    graph = _graph() if graph is None else graph
    profile = replace(config.profiles[0], jurisdiction=graph)
    command = {**command, "profile_digest": profile.digest.value}
    context = profile.context_for(command["motion_id"], command["motion_revision"], command["motion_text"], Digest.sha256(command["evidence_digest"]))
    grant = replace(grant, context_digest=context.digest)
    targets = tuple(CouncilProfile(name.lower() + "-profile", name, "appeal-roster", (CouncilSeat("new-seat", Fraction(1)),),
        profile.contract_digest, jurisdiction=graph) for name in ("Parent", "Peer", "Root"))
    speaker = StatementGrant("statement-A", "speaker-A", "A", command["session_id"], context.digest,
        http.NOW + timedelta(hours=1), statements.KEY)
    config = replace(config, profiles=(profile, *targets), authenticator=ConfiguredVoteAuthenticator((grant,), clock=lambda: http.NOW),
        statement_authenticator=ConfiguredCouncilStatementAuthenticator((speaker,), clock=lambda: http.NOW))
    client = http.client_for(config)
    created = start.create(client, command)
    assert created.status_code == 201, created.text
    view = created.json()
    if retained:
        signed = statements._body(view, kind="OPPOSITION", evidence_digest=None, text="Exact authenticated dissent λ\r\nKeep it.\r")
        response = _post(client, command["session_id"], "statements", signed)
        assert response.status_code == 200, response.text
        for operation, body in (("observations", {"context_digest": context.digest.value, "kind": "woland_interjection",
                "text": "Operator-attributed argument", "request_id": "source-observation"}),
            ("attendance", {"context_digest": context.digest.value, "request_id": "source-attendance", "target_type": "SEAT",
                "target_id": "A", "presence": "PRESENT", "note": "Operator report"})):
            response = _post(client, command["session_id"], operation, body)
            assert response.status_code == 200, response.text
    if phase in ("resolved", "rejected", "unkeyed"):
        choice = "NAY" if phase == "rejected" else "AYE"
        response = _post(client, command["session_id"], "votes", {"ballots": [http.ballot(grant, choice)]})
        assert response.status_code == 200, response.text
    if phase != "active":
        operation = {"resolved": "decision", "unkeyed": "decision", "rejected": "rejection", "no-quorum": "no-quorum"}[phase]
        body = {"motion_text": command["motion_text"]}
        if phase != "unkeyed":
            body["request_id"] = "source-final"
        if operation != "decision":
            body["context_digest"] = context.digest.value
        response = _post(client, command["session_id"], operation, body)
        assert response.status_code == 200, response.text
    return SimpleNamespace(client=client, config=config, command=command, grant=grant, targets=targets,
        source=_read(client, command["session_id"]))


def _body(case, *, target="Parent", **changes):
    source = case.source
    profile = next(profile for profile in case.targets if profile.council_id == target)
    receipt = source["decree"] or source["rejection"] or source["no_quorum_close"] or {"receipt_digest": "a" * 64}
    return {"child_session_id": "appeal-child", "request_id": "appeal-once", "expected_source_revision": source["storage_revision"],
        "source_context_digest": source["context_digest"], "source_receipt_digest": receipt["receipt_digest"],
        "profile_id": profile.profile_id, "profile_digest": profile.digest.value,
        "route_kind": "PEER_REVIEW" if target == "Peer" else "ESCALATION", "motion_id": "appeal-motion",
        "topic": "Review the bounded source", "reason": REASON, "new_evidence_text": NEW_EVIDENCE, **changes}


def _appeal(case, body=None, *, client=None, query=True):
    return _post(client or case.client, case.source["session_id"], "appeal", body or _body(case), query=query)


def _accepted(case, body=None, **kwargs):
    response = _appeal(case, body, **kwargs)
    assert response.status_code == 201, response.text
    return response.json()


def _child_auth(case, child, principal="independent-reviewer"):
    grant = replace(case.grant, grant_id="child-grant", principal_id=principal, seat_id="new-seat",
        session_id=child["session_id"], context_digest=Digest.sha256(child["context_digest"]))
    config = replace(case.config, authenticator=ConfiguredVoteAuthenticator((grant,), clock=lambda: http.NOW))
    return http.client_for(config), grant


def _source_snapshot(case):
    row = next(row for row in jurisdiction._snapshot(case.config)["council_sessions"] if row["session_id"] == case.source["session_id"])
    view = case.source
    return {"schema": "oegov-appeal-source-v1", "session_id": view["session_id"], "storage_revision": view["storage_revision"],
        "topic": view["topic"], "decision": json.loads(row["decision_json"]), "motion_text": view["motion_text"], "status": view["status"],
        "finalization_request": json.loads(row["finalization_request_json"]),
        "receipt_digest": (view["decree"] or view["rejection"])["receipt_digest"], "statements": view["statements"],
        "observations": json.loads(row["observations_json"]), "attendance": {"provenance": "OPERATOR_REPORTED",
            "identity_verification": "UNVERIFIED", "entries": view["attendance"]["entries"]},
        "fixture_observations": view["fixture_observations"], "original_evidence": {"digest": view["context"]["evidence_digest"],
            "content_status": "RETAINED_FIXTURE_INPUT_BYTES" if view["fixture_observations"] else "REFERENCE_ONLY"},
        "prior_appeal": view["appeal_link"], "authority_effect": "None"}


def _oracle(case, body, child):
    source = _source_snapshot(case)
    source_digest = _hash(source)
    evidence_digest = hashlib.sha256(body["new_evidence_text"].encode()).hexdigest()
    motion = {"schema": "oegov-appeal-motion-v1", "source_session_id": case.source["session_id"],
        "source_context_digest": case.source["context_digest"], "source_receipt_digest": source["receipt_digest"],
        "source_snapshot_digest": source_digest, "profile_id": body["profile_id"], "profile_digest": body["profile_digest"],
        "route_kind": body["route_kind"], "reason": body["reason"], "new_evidence_digest": evidence_digest, "authority_effect": "None"}
    assert child["motion_text"] == _canonical(motion)
    assert child["context"]["motion_digest"] == hashlib.sha256(_canonical(motion).encode()).hexdigest()
    evidence = {"schema": "oegov-appeal-evidence-v1", "source_snapshot_digest": source_digest, "new_evidence_digest": evidence_digest}
    assert child["context"]["evidence_digest"] == _hash(evidence)
    expected = {"schema": "oegov-council-appeal-v1", "command": body,
        "command_digest": _hash({"schema": "oegov-appeal-command-v1", "source_session_id": case.source["session_id"], **body}),
        "source": source, "source_snapshot_digest": source_digest, "child_context_digest": child["context_digest"],
        "evidence_text": _canonical(evidence), "authority_effect": "None"}
    assert child["appeal_link"] == {**expected, "link_digest": _hash(expected)}
    assert child["context"]["appeal_binding"] == _hash({"schema": "oegov-appeal-binding-v1",
        "source_snapshot_digest": source_digest, "command_digest": expected["command_digest"]})
    assert child["context_digest"] == _hash({"context": child["context"], "policy": jurisdiction.POLICY})
    stored = next(row for row in jurisdiction._snapshot(case.config)["council_sessions"] if row["session_id"] == child["session_id"])
    assert stored["decision_json"] == _canonical({"schema": "oegov-standard-decision-v3", "authority_effect": "None",
        "context": child["context"], "context_digest": child["context_digest"], "ballots": []})


@pytest.mark.parametrize("target,phase,query", [("Parent", "resolved", True), ("Peer", "rejected", False)])
def test_public_appeal_creates_independent_child(start_host, target, phase, query):
    case = _case(start_host, phase=phase)
    body = _body(case, target=target)
    before = jurisdiction._snapshot(case.config)
    child = _accepted(case, body, query=query)
    _oracle(case, body, child)
    assert child["status"] == "CONVENED" and child["storage_revision"] == 1 and child["outcome"] == "NO_QUORUM"
    assert child["context"]["council_id"] == target and child["context"]["motion_revision"] == 1
    assert child["context"]["jurisdiction"] == case.source["context"]["jurisdiction"]
    assert child["ballots"] == [] and child["statements"]["entries"] == [] and child["fixture_observations"] == []
    assert child["attendance"]["entries"] == [] and all(not entries for entries in child["observations"].values())
    assert child["decree"] is child["rejection"] is child["no_quorum_close"] is None
    assert child["authority_effect"] == "None"
    after = jurisdiction._snapshot(case.config)
    assert after["council_sessions"][0] == before["council_sessions"][0]
    assert after["governance_events"] == before["governance_events"] and after["governance_outbox"] == before["governance_outbox"]
    assert _read(http.client_for(case.config), child["session_id"]) == child


@pytest.mark.parametrize("phase", ["active", "no-quorum", "unkeyed"])
def test_only_explicit_terminal_decisions_can_be_appealed(start_host, phase):
    case = _case(start_host, phase=phase)
    before = jurisdiction._snapshot(case.config)
    _error(_appeal(case), "APPEAL_SOURCE_REQUIRED")
    assert jurisdiction._snapshot(case.config) == before


@pytest.mark.parametrize("changes,code", [({"expected_source_revision": 1}, "SESSION_REVISION_CONFLICT"),
    ({"source_context_digest": "0" * 64}, "APPEAL_SOURCE_MISMATCH"),
    ({"source_receipt_digest": "0" * 64}, "APPEAL_SOURCE_MISMATCH"),
    ({"profile_digest": "0" * 64}, "COUNCIL_PROFILE_CHANGED"),
    ({"profile_id": "absent"}, "COUNCIL_PROFILE_NOT_FOUND"),
    ({"route_kind": "PEER_REVIEW"}, "APPEAL_ROUTE_REFUSED"),
    ({"new_evidence_text": "supplied-evidence-reference"}, "INVALID_APPEAL_LINK")])
def test_mismatched_frozen_source_route_or_profile_refuses_without_writes(start_host, changes, code):
    case = _case(start_host)
    before = jurisdiction._snapshot(case.config)
    _error(_appeal(case, _body(case, **changes)), code)
    assert jurisdiction._snapshot(case.config) == before


@pytest.mark.parametrize("mode,code", [("undeclared", "APPEAL_ROUTE_REFUSED"), ("changed-topology", "APPEAL_ROUTE_REFUSED"),
    ("foreign-contract", "APPEAL_ROUTE_REFUSED"), ("target-outside-scope", "APPEAL_TARGET_SCOPE_REFUSED")])
def test_target_must_have_exact_declared_route_and_own_scope(start_host, mode, code):
    graph = _graph()
    if mode == "target-outside-scope":
        graph = replace(graph, councils=tuple(replace(node, can_decide=(), cannot_decide=("LOCAL_CHANGE",))
            if node.council_id == "Parent" else node for node in graph.councils))
    case = _case(start_host, graph=graph)
    target = case.targets[2] if mode == "undeclared" else case.targets[0]
    if mode == "changed-topology":
        target = replace(target, jurisdiction=replace(graph, topology_revision="changed"))
    if mode == "foreign-contract":
        target = replace(target, contract_digest=http.digest("different contract"))
    config = replace(case.config, profiles=(target,))
    body = _body(case, profile_id=target.profile_id, profile_digest=target.digest.value)
    before = jurisdiction._snapshot(config)
    _error(_appeal(case, body, client=http.client_for(config)), code)
    assert jurisdiction._snapshot(config) == before


@pytest.mark.parametrize("field,value", [("expected_source_revision", True), ("source_context_digest", "not-digest"),
    ("route_kind", "DELEGATION"), ("source", {}), ("reason", "\ud800")])
def test_strict_public_command_cannot_supply_source_or_coerce_wire_fields(start_host, field, value):
    case = _case(start_host)
    before = jurisdiction._snapshot(case.config)
    response = case.client.post(start.PREFIX + "/appeal", params={"session_id": case.source["session_id"]},
        headers={**http.HEADERS, "Content-Type": "application/json"}, content=_canonical(_body(case, **{field: value})))
    _error(response, "INVALID_DECISION_REQUEST", 422)
    assert jurisdiction._snapshot(case.config) == before


def test_child_requires_new_independent_principal_and_direct_aggregate_cannot_bypass(start_host):
    case = _case(start_host)
    child = _accepted(case)
    client, prohibited = _child_auth(case, child, principal=case.grant.principal_id)
    before = jurisdiction._snapshot(case.config)
    _error(_post(client, child["session_id"], "votes", {"ballots": [http.ballot(prohibited)]}), "APPEAL_PRINCIPAL_CONFLICT")
    assert jurisdiction._snapshot(case.config) == before
    uow = SqliteGovernanceUnitOfWork(str(case.config.database_path))
    try:
        store = SqliteSessionStore(uow)
        session = store.get(child["session_id"])
        raw = http.ballot(prohibited)
        ballot = SignedBallot(raw["session_id"], Digest.sha256(raw["context_digest"]), raw["principal_id"], raw["seat_id"],
            raw["grant_id"], CouncilVoteChoice(raw["choice"]), raw["signature"])
        session.decision = session.decision.with_ballots((ballot,))
        decree = ResolutionDecree("Parent", child["motion_text"], session.decision.receipt_digest(session.id.value))
        with pytest.raises(DomainInvariantError, match="APPEAL_PRINCIPAL_CONFLICT"):
            session.ratify_resolution(decree)
        with pytest.raises(DomainInvariantError, match="APPEAL_PRINCIPAL_CONFLICT"), uow:
            store.save(session)
    finally:
        uow.close()
    assert jurisdiction._snapshot(case.config) == before
    independent, grant = _child_auth(case, child)
    admitted = _post(independent, child["session_id"], "votes", {"ballots": [http.ballot(grant)]})
    assert admitted.status_code == 200, admitted.text
    final = _post(independent, child["session_id"], "decision", {"motion_text": child["motion_text"], "request_id": "child-final"})
    assert final.status_code == 200, final.text
    assert final.json()["decree"]["receipt_digest"] == _hash({"schema": "oegov-standard-decision-v3",
        "session_id": child["session_id"], "context_digest": child["context_digest"], "authority_effect": "None",
        "outcome": "SUPPORTED_PROPOSAL", "ballots": [{"scheme": "oegov-ballot-hmac-sha256-v1", **http.ballot(grant)}]})
    assert final.json()["appeal_link"] == child["appeal_link"]
    assert _read(case.client, case.source["session_id"]) == case.source


def test_exact_retry_returns_advanced_child_without_source_profiles_authentication_or_save(start_host, monkeypatch):
    case = _case(start_host)
    body = _body(case)
    child = _accepted(case, body)
    client, grant = _child_auth(case, child)
    assert _post(client, child["session_id"], "votes", {"ballots": [http.ballot(grant)]}).status_code == 200
    final = _post(client, child["session_id"], "decision", {"motion_text": child["motion_text"], "request_id": "child-final"})
    assert final.status_code == 200, final.text
    with closing(sqlite3.connect(case.config.database_path)) as conn:
        conn.execute("DELETE FROM council_sessions WHERE session_id=?", (case.source["session_id"],))
        conn.commit()
    original_get = SqliteSessionStore.get
    def child_only(store, sid):
        assert sid == body["child_session_id"], "Historical retry attempted to reload source"
        return original_get(store, sid)
    monkeypatch.setattr(SqliteSessionStore, "get", child_only)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    config = replace(case.config, profiles=(), authenticator=ConfiguredVoteAuthenticator((), clock=lambda: http.NOW))
    monkeypatch.setattr(config.authenticator, "verify", _forbidden)
    before = jurisdiction._snapshot(config)
    retry = _accepted(case, body, client=http.client_for(config))
    assert retry == final.json() and jurisdiction._snapshot(config) == before


@pytest.mark.parametrize("changes", [{"request_id": "another-key"}, {"reason": "Changed reason"},
    {"profile_digest": "1" * 64}, {"source_context_digest": "2" * 64}, {"new_evidence_text": "Changed evidence"}])
def test_existing_child_exact_command_conflicts_are_not_reinterpreted(start_host, changes):
    case = _case(start_host)
    _accepted(case)
    before = jurisdiction._snapshot(case.config)
    _error(_appeal(case, _body(case, **changes)), "APPEAL_REQUEST_CONFLICT")
    assert jurisdiction._snapshot(case.config) == before


def test_second_level_appeal_excludes_every_ancestor_ballot_principal(start_host):
    case = _case(start_host)
    child = _accepted(case)
    client, first_reviewer = _child_auth(case, child)
    assert _post(client, child["session_id"], "votes", {"ballots": [http.ballot(first_reviewer)]}).status_code == 200
    final = _post(client, child["session_id"], "decision", {"motion_text": child["motion_text"], "request_id": "child-final"})
    assert final.status_code == 200, final.text
    second = SimpleNamespace(**{**vars(case), "source": final.json()})
    body = _body(second, target="Root", child_session_id="grandchild", request_id="appeal-twice", new_evidence_text="Further new evidence")
    grandchild = _accepted(second, body)
    assert grandchild["appeal_link"]["source"]["prior_appeal"] == child["appeal_link"]
    for principal in (case.grant.principal_id, first_reviewer.principal_id):
        voter, grant = _child_auth(case, grandchild, principal=principal)
        before = jurisdiction._snapshot(case.config)
        _error(_post(voter, grandchild["session_id"], "votes", {"ballots": [http.ballot(grant)]}), "APPEAL_PRINCIPAL_CONFLICT")
        assert jurisdiction._snapshot(case.config) == before


def test_no_quorum_appeal_cannot_drop_principal_provenance_through_resumption(start_host):
    case = _case(start_host)
    child = _accepted(case)
    closed = _post(case.client, child["session_id"], "no-quorum", {"context_digest": child["context_digest"],
        "motion_text": child["motion_text"], "request_id": "appeal-no-quorum"})
    assert closed.status_code == 200, closed.text
    profile = case.targets[0]
    before = jurisdiction._snapshot(case.config)
    result = _post(case.client, child["session_id"], "resume", {"session_id": "unbound-resumption",
        "request_id": "escape-attempt", "profile_id": profile.profile_id, "profile_digest": profile.digest.value,
        "source_context_digest": child["context_digest"],
        "source_receipt_digest": closed.json()["no_quorum_close"]["receipt_digest"]})
    _error(result, "APPEAL_RESUMPTION_UNAVAILABLE")
    assert jurisdiction._snapshot(case.config) == before
    assert _read(case.client, child["session_id"]) == closed.json()
    assert _read(case.client, case.source["session_id"]) == case.source


def test_failed_child_persistence_rolls_back_and_retry_creates_once(start_host, monkeypatch):
    case = _case(start_host)
    original = SqliteSessionStore.save
    def fail_after_write(store, session):
        original(store, session)
        raise sqlite3.OperationalError("owned post-insert failure")
    before = jurisdiction._snapshot(case.config)
    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fail_after_write)
        _error(_appeal(case), "DECISION_STORAGE_UNAVAILABLE", 503)
    assert jurisdiction._snapshot(case.config) == before
    child = _accepted(case)
    assert child["storage_revision"] == 1
    assert len(jurisdiction._snapshot(case.config)["council_sessions"]) == 2


@pytest.mark.parametrize("mode", ["foreign-child", "statement-proof", "source-status", "omitted-raw-field", "duplicate-key"])
def test_corrupt_retained_appeal_refuses_reopen_and_exact_retry_without_writes(start_host, mode):
    case = _case(start_host)
    child = _accepted(case)
    payload = deepcopy(child["appeal_link"])
    if mode == "foreign-child":
        payload["command"]["child_session_id"] = "foreign-child"
        payload["command_digest"] = _hash({"schema": "oegov-appeal-command-v1",
            "source_session_id": case.source["session_id"], **payload["command"]})
    elif mode == "statement-proof":
        payload["source"]["statements"]["entries"][0]["statement"]["text"] += " changed"
    elif mode == "source-status":
        payload["source"]["status"] = "REJECTED"
    elif mode == "omitted-raw-field":
        del payload["source"]["observations"]
    payload["link_digest"] = _hash({key: value for key, value in payload.items() if key != "link_digest"})
    raw = _canonical(payload)
    if mode == "duplicate-key":
        raw = raw.replace('"route_kind":"ESCALATION"', '"route_kind":"PEER_REVIEW","route_kind":"ESCALATION"')
    with closing(sqlite3.connect(case.config.database_path)) as conn:
        conn.execute("UPDATE council_sessions SET appeal_json=? WHERE session_id=?", (raw, child["session_id"]))
        conn.commit()
    before = jurisdiction._snapshot(case.config)
    response = case.client.get(start.PREFIX + "/decision", params={"session_id": child["session_id"]}, headers=http.HEADERS)
    _error(response, "INVALID_STORED_APPEAL", 500)
    _error(_appeal(case), "INVALID_STORED_APPEAL", 500)
    assert jurisdiction._snapshot(case.config) == before


def test_valid_link_transplant_to_another_child_is_refused(start_host):
    case = _case(start_host)
    first = _accepted(case)
    second = _accepted(case, _body(case, child_session_id="other-child", request_id="other-child-key"))
    with closing(sqlite3.connect(case.config.database_path)) as conn:
        conn.execute("UPDATE council_sessions SET appeal_json=? WHERE session_id=?", (_canonical(first["appeal_link"]), second["session_id"]))
        conn.commit()
    before = jurisdiction._snapshot(case.config)
    response = case.client.get(start.PREFIX + "/decision", params={"session_id": second["session_id"]}, headers=http.HEADERS)
    _error(response, "INVALID_STORED_APPEAL", 500)
    assert jurisdiction._snapshot(case.config) == before
    assert _read(case.client, first["session_id"]) == first


def test_missing_appeal_link_cannot_downgrade_child_into_ordinary_voting_session(start_host):
    case = _case(start_host)
    child = _accepted(case)
    client, grant = _child_auth(case, child, principal=case.grant.principal_id)
    with closing(sqlite3.connect(case.config.database_path)) as conn:
        conn.execute("UPDATE council_sessions SET appeal_json=NULL WHERE session_id=?", (child["session_id"],))
        conn.commit()
    before = jurisdiction._snapshot(case.config)
    responses = (client.get(start.PREFIX + "/decision", params={"session_id": child["session_id"]}, headers=http.HEADERS),
        _post(client, child["session_id"], "votes", {"ballots": [http.ballot(grant)]}))
    assert [response.status_code for response in responses] == [500, 500]
    for response in responses:
        _error(response, "INVALID_STORED_APPEAL", 500)
    assert jurisdiction._snapshot(case.config) == before


def test_retained_appeal_source_cannot_omit_its_bound_ancestor_link(start_host):
    from omega_engine_governance.domain.council_deliberation.appeal_source import (
        AppealSourceSnapshot,
    )
    from omega_engine_governance.infrastructure.council_deliberation.appeal_source_codec import (
        decode_appeal_source,
    )

    case = _case(start_host)
    child = _accepted(case)
    client, grant = _child_auth(case, child)
    assert _post(client, child["session_id"], "votes", {"ballots": [http.ballot(grant)]}).status_code == 200
    final = _post(client, child["session_id"], "decision", {"motion_text": child["motion_text"], "request_id": "child-final"})
    assert final.status_code == 200, final.text
    uow = SqliteGovernanceUnitOfWork(str(case.config.database_path))
    try:
        session = SqliteSessionStore(uow).get(child["session_id"])
    finally:
        uow.close()
    retained = AppealSourceSnapshot.from_session(session).to_payload()
    assert decode_appeal_source(deepcopy(retained)).to_payload() == retained
    assert retained["prior_appeal"] == child["appeal_link"]
    corrupted = deepcopy(retained)
    corrupted["prior_appeal"] = None
    # Recompute the changed source digest: this control must reject missing provenance, not a stale outer hash.
    assert _hash(corrupted) != _hash(retained)
    before = jurisdiction._snapshot(case.config)
    with pytest.raises(DomainInvariantError, match="INVALID_STORED_APPEAL_SOURCE"):
        decode_appeal_source(corrupted)
    assert jurisdiction._snapshot(case.config) == before


def test_standalone_bound_decision_verifier_requires_retained_appeal_link(start_host, monkeypatch):
    case = _case(start_host)
    child = _accepted(case)
    client, grant = _child_auth(case, child)
    admitted = _post(client, child["session_id"], "votes", {"ballots": [http.ballot(grant)]})
    assert admitted.status_code == 200, admitted.text
    uow = SqliteGovernanceUnitOfWork(str(case.config.database_path))
    try:
        session = SqliteSessionStore(uow).get(child["session_id"])
    finally:
        uow.close()
    auth = ConfiguredVoteAuthenticator((grant,), clock=lambda: http.NOW)
    arguments = {"session_id": child["session_id"], "expected_context_digest": session.decision.context.digest,
        "motion_text": child["motion_text"], "authenticator": auth}
    before = jurisdiction._snapshot(case.config)
    with monkeypatch.context() as patch:
        patch.setattr(auth, "verify", _forbidden)
        with pytest.raises(DomainInvariantError, match="APPEAL_LINK_REQUIRED"):
            verify_bound_council_decision(session.decision, **arguments)
    assert verify_bound_council_decision(session.decision, appeal_link=session.appeal_link, **arguments) == session.decision
    assert jurisdiction._snapshot(case.config) == before


def test_missing_jurisdiction_and_legacy_reopen_do_not_invent_appeal_routes(start_host):
    client, config, command, _ = start_host
    jurisdiction._created(start_host)
    jurisdiction._vote(start_host)
    final = jurisdiction._post(start_host, "decision", {"motion_text": start.MOTION, "request_id": "legacy-final"})
    assert final.status_code == 200, final.text
    assert final.json()["appeal_link"] is None
    case = SimpleNamespace(client=client, config=config, source=final.json(), targets=(replace(config.profiles[0], council_id="Parent"),))
    before = jurisdiction._snapshot(config)
    _error(_appeal(case), "APPEAL_SOURCE_REQUIRED")
    assert jurisdiction._snapshot(config) == before
    with closing(sqlite3.connect(config.database_path)) as conn:
        conn.execute("ALTER TABLE council_sessions DROP COLUMN appeal_json")
        conn.commit()
    reopened = start.read(http.client_for(config), command)
    assert reopened.status_code == 200, reopened.text
    assert reopened.json() == final.json()


def test_native_fixture_raw_artifacts_and_original_evidence_are_retained_in_appeal(fixture_host, monkeypatch):
    case = _case(fixture_host, phase="active")
    body = fixtures._body(case.source)
    captured = _post(case.client, case.source["session_id"], "fixture-observations", body)
    assert captured.status_code == 200, captured.text
    ballot = _post(case.client, case.source["session_id"], "votes", {"ballots": [http.ballot(case.grant)]})
    assert ballot.status_code == 200, ballot.text
    final = _post(case.client, case.source["session_id"], "decision", {"motion_text": case.command["motion_text"], "request_id": "native-source-final"})
    assert final.status_code == 200, final.text
    case.source = final.json()
    monkeypatch.setattr(case.config.fixture_runner, "run", _forbidden)
    old = jurisdiction._snapshot(case.config)
    child = _accepted(case)
    _oracle(case, _body(case), child)
    retained = child["appeal_link"]["source"]["fixture_observations"]
    assert retained == captured.json()["fixture_observations"]
    assert retained[0]["command"]["evidence_text"] == fixtures.EVIDENCE
    assert json.loads(retained[0]["input_json"])["evidence_text"] == fixtures.EVIDENCE
    assert child["appeal_link"]["source"]["original_evidence"] == {
        "digest": hashlib.sha256(fixtures.EVIDENCE.encode()).hexdigest(), "content_status": "RETAINED_FIXTURE_INPUT_BYTES"}
    assert child["fixture_observations"] == []
    assert jurisdiction._snapshot(case.config)["council_sessions"][0] == old["council_sessions"][0]
    assert _read(http.client_for(case.config), child["session_id"]) == child
