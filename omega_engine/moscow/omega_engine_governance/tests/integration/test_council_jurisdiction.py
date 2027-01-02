"""Frozen jurisdiction constrains positive proposals without granting execution authority."""

import hashlib
import importlib
import json
import sqlite3
from contextlib import closing
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction

import pytest

from omega_engine_governance.domain.council_deliberation import action_review
from omega_engine_governance.domain.council_deliberation.action_follow_up import ActionFollowUpSpec
from omega_engine_governance.domain.council_deliberation.action_review import (
    ActionReviewCommand,
    CouncilReviewSnapshot,
)
from omega_engine_governance.domain.council_deliberation.decision import CouncilSeat
from omega_engine_governance.domain.council_deliberation.resolution_decree import ResolutionDecree
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation import action_review_codec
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
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import test_council_resumption as resumption
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

start_host = start.start_host
POLICY = {"id": "standard-proposal-v1", "quorum": "2 * participating_weight > seated_voting_weight",
    "approval": "2 * aye_weight > participating_weight", "abstentions": "participate without affirmative weight",
    "recusals": "cannot vote; retain seated voting weight", "authority_effect": "None"}


def _module():
    return importlib.import_module("omega_engine_governance.domain.council_deliberation.council_jurisdiction")


def _canonical(payload):
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def _hash(payload):
    return hashlib.sha256(_canonical(payload)).hexdigest()


def _jurisdiction(scope="LOCAL_CHANGE"):
    module = _module()
    nodes = (module.CouncilJurisdictionNode("LogosTechne", parents=("Parent",),
                can_decide=("LOCAL_CHANGE",), cannot_decide=("GLOBAL_CHANGE",)),
             module.CouncilJurisdictionNode("Parent", can_decide=("GLOBAL_CHANGE",)),
             module.CouncilJurisdictionNode("Peer", can_decide=("LOCAL_CHANGE",)))
    routes = (module.CouncilRoute("LogosTechne", "Parent", "ESCALATION"),
              module.CouncilRoute("Parent", "LogosTechne", "DELEGATION"),
              module.CouncilRoute("LogosTechne", "Peer", "PEER_REVIEW"))
    return module.CouncilJurisdiction("topology-1", scope, nodes, routes)


def _host(original, scope="LOCAL_CHANGE"):
    _, config, command, old_grant = original
    profile = replace(config.profiles[0], jurisdiction=_jurisdiction(scope))
    command = {**command, "profile_digest": profile.digest.value}
    context = profile.context_for(command["motion_id"], command["motion_revision"],
        command["motion_text"], http.digest("supplied-evidence-reference"))
    grant = replace(old_grant, context_digest=context.digest)
    config = replace(config, profiles=(profile,), authenticator=ConfiguredVoteAuthenticator((grant,), clock=lambda: http.NOW))
    return http.client_for(config), config, command, grant


def _post(host, operation, body):
    client, _, command, _ = host
    return client.post(start.PREFIX + "/" + operation, params={"session_id": command["session_id"]},
        headers=http.HEADERS, json=body)


def _created(host):
    result = start.create(host[0], host[2])
    assert result.status_code == 201, result.text
    return result.json()


def _vote(host, choice="AYE"):
    result = _post(host, "votes", {"ballots": [http.ballot(host[3], choice)]})
    assert result.status_code == 200, result.text
    return result.json()


def _snapshot(config):
    with closing(sqlite3.connect(config.database_path)) as conn:
        conn.row_factory = sqlite3.Row
        return {table: [dict(row) for row in conn.execute(f"SELECT * FROM {table} ORDER BY rowid")]
            for table in ("council_sessions", "governance_events", "governance_outbox")}


def _refused(response, code, status=409):
    assert response.status_code == status, response.text
    assert response.json() == {"detail": {"code": code}}


def _forbidden(*args, **kwargs):
    pytest.fail("Jurisdiction refusal must precede Blackrod audit or any provider effect")


def _literal_jurisdiction(scope="LOCAL_CHANGE"):
    return {"schema": "oegov-council-jurisdiction-v1", "topology_revision": "topology-1", "motion_scope": scope,
        "councils": [{"council_id": "LogosTechne", "parents": ["Parent"], "can_decide": ["LOCAL_CHANGE"],
                      "cannot_decide": ["GLOBAL_CHANGE"]},
                     {"council_id": "Parent", "parents": [], "can_decide": ["GLOBAL_CHANGE"], "cannot_decide": []},
                     {"council_id": "Peer", "parents": [], "can_decide": ["LOCAL_CHANGE"], "cannot_decide": []}],
        "routes": [{"source_council_id": "LogosTechne", "target_council_id": "Parent", "kind": "ESCALATION"},
                   {"source_council_id": "LogosTechne", "target_council_id": "Peer", "kind": "PEER_REVIEW"},
                   {"source_council_id": "Parent", "target_council_id": "LogosTechne", "kind": "DELEGATION"}],
        "authority_effect": "None"}


def _literal_profile(*, scoped=True):
    payload = {"profile_id": "techne-standard", "council_id": "LogosTechne", "roster_revision": "roster-1",
        "seats": [{"seat_id": "A", "weight": [1, 1], "role": "VOTER", "recused": False}],
        "contract_digest": hashlib.sha256(b"contract").hexdigest(), "policy_id": "standard-proposal-v1"}
    if scoped:
        payload["jurisdiction"] = _literal_jurisdiction()
    return payload


def _literal_context(*, scoped=True):
    payload = _literal_profile(scoped=scoped)
    del payload["profile_id"]
    return {**payload, "motion_id": "motion-1", "motion_revision": 1,
        "motion_digest": hashlib.sha256(start.MOTION.encode()).hexdigest(),
        "evidence_digest": hashlib.sha256(b"supplied-evidence-reference").hexdigest()}


def _session(host):
    uow = SqliteGovernanceUnitOfWork(str(host[1].database_path))
    try:
        return SqliteSessionStore(uow).get(host[2]["session_id"])
    finally:
        uow.close()


def test_host_jurisdiction_api_exposes_frozen_typed_payload():
    module = _module()
    jurisdiction = module.CouncilJurisdiction("topology-1", "LOCAL_CHANGE", (
        module.CouncilJurisdictionNode("LogosTechne", can_decide=("LOCAL_CHANGE",)),))
    assert jurisdiction.to_payload() == {
        "schema": "oegov-council-jurisdiction-v1", "topology_revision": "topology-1",
        "motion_scope": "LOCAL_CHANGE", "councils": [{"council_id": "LogosTechne", "parents": [],
            "can_decide": ["LOCAL_CHANGE"], "cannot_decide": []}], "routes": [], "authority_effect": "None"}


def test_public_supported_out_of_scope_motion_refuses_before_audit_and_writes(start_host, monkeypatch):
    host = _host(start_host, "GLOBAL_CHANGE")
    _created(host)
    supported = _vote(host)
    assert supported["outcome"] == "SUPPORTED_PROPOSAL"
    before = _snapshot(host[1])
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    response = _post(host, "decision", {"motion_text": start.MOTION, "request_id": "out-of-scope"})
    _refused(response, "MOTION_SCOPE_REQUIRES_ESCALATION")
    assert _snapshot(host[1]) == before
    assert start.read(http.client_for(host[1]), host[2]).json() == supported


@pytest.mark.parametrize("scoped", [False, True], ids=["literal-legacy-v1", "configured-v2"])
def test_public_create_reopen_vote_finalize_preserves_literal_versioned_hashes(start_host, scoped):
    host = _host(start_host) if scoped else start_host
    version = 2 if scoped else 1
    profile = _literal_profile(scoped=scoped)
    context = _literal_context(scoped=scoped)
    assert host[1].profiles[0].to_payload() == profile
    assert host[2]["profile_digest"] == _hash({"schema": f"oegov-council-profile-v{version}", **profile})
    created = _created(host)
    assert created["context"] == context
    assert created["context_digest"] == _hash({"context": context, "policy": POLICY})
    assert start.read(http.client_for(host[1]), host[2]).json() == created
    _vote(host)
    ballot = {"scheme": "oegov-ballot-hmac-sha256-v1", **http.ballot(host[3])}
    receipt = _hash({"schema": f"oegov-standard-decision-v{version}", "session_id": host[2]["session_id"],
        "context_digest": created["context_digest"], "ballots": [ballot],
        "outcome": "SUPPORTED_PROPOSAL", "authority_effect": "None"})
    body = {"motion_text": start.MOTION, "request_id": "ratify-scoped"}
    final = _post(host, "decision", body)
    assert final.status_code == 200, final.text
    assert final.json()["status"] == "RESOLVED"
    assert final.json()["decree"] == {"text": start.MOTION, "receipt_digest": receipt}
    saved = _snapshot(host[1])
    decision = {"schema": f"oegov-standard-decision-v{version}", "authority_effect": "None",
        "context": context, "context_digest": created["context_digest"], "ballots": [ballot]}
    assert saved["council_sessions"][0]["decision_json"] == _canonical(decision).decode()
    offline = replace(host[1], profiles=(), authenticator=ConfiguredVoteAuthenticator((), clock=lambda: http.NOW))
    reopened = (http.client_for(offline), offline, host[2], host[3])
    assert start.read(reopened[0], host[2]).json() == final.json()
    assert _post(reopened, "decision", body).json() == final.json()
    assert _snapshot(host[1]) == saved


@pytest.mark.parametrize("scope", ["GLOBAL_CHANGE", "UNDECLARED_SCOPE"])
def test_aggregate_positive_transition_cannot_bypass_scope_gate(start_host, scope):
    host = _host(start_host, scope)
    _created(host)
    _vote(host)
    session = _session(host)
    before = deepcopy(session)
    decree = ResolutionDecree("LogosTechne", start.MOTION, session.decision.receipt_digest(session.id.value))
    with pytest.raises(DomainInvariantError, match="MOTION_SCOPE_REQUIRES_ESCALATION"):
        session.ratify_resolution(decree)
    assert session.status == before.status and session.decree is None
    assert session.decision == before.decision and session.storage_revision == before.storage_revision


@pytest.mark.parametrize("operation,choice,status", [("rejection", "NAY", "REJECTED"),
                                                     ("no-quorum", None, "CLOSED_NO_QUORUM")])
def test_out_of_scope_negative_closure_does_not_claim_positive_decision_authority(start_host, monkeypatch, operation, choice, status):
    host = _host(start_host, "GLOBAL_CHANGE")
    created = _created(host)
    if choice:
        _vote(host, choice)
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    result = _post(host, operation, {"context_digest": created["context_digest"],
        "motion_text": start.MOTION, "request_id": "negative-close"})
    assert result.status_code == 200, result.text
    assert result.json()["status"] == status and result.json()["decree"] is None
    assert result.json()["authority_effect"] == "None"
    assert start.read(http.client_for(host[1]), host[2]).json() == result.json()


@pytest.mark.parametrize("mutation", ["scope", "topology", "routes", "bounds"])
def test_changed_host_jurisdiction_pins_refuse_before_creation_or_old_ballot_admission(start_host, mutation):
    host = _host(start_host)
    _created(host)
    old = host[1].profiles[0]
    jurisdiction = old.jurisdiction
    if mutation == "scope":
        changed = replace(jurisdiction, motion_scope="GLOBAL_CHANGE")
    elif mutation == "topology":
        changed = replace(jurisdiction, topology_revision="topology-2")
    elif mutation == "routes":
        changed = replace(jurisdiction, routes=())
    else:
        changed = replace(jurisdiction, councils=tuple(replace(node, cannot_decide=("GLOBAL_CHANGE", "NEW_SCOPE"))
            if node.council_id == "LogosTechne" else node for node in jurisdiction.councils))
    profile = replace(old, jurisdiction=changed)
    assert profile.digest != old.digest
    changed_client = http.client_for(replace(host[1], profiles=(profile,)))
    before = _snapshot(host[1])
    _refused(start.create(changed_client, {**host[2], "session_id": "stale-pin"}), "COUNCIL_PROFILE_CHANGED")
    new_command = {**host[2], "session_id": "changed-pin", "profile_digest": profile.digest.value}
    new = start.create(changed_client, new_command)
    assert new.status_code == 201, new.text
    assert new.json()["context_digest"] != host[3].context_digest.value
    bad = changed_client.post(start.PREFIX + "/votes", params={"session_id": new_command["session_id"]}, headers=http.HEADERS,
        json={"ballots": [http.ballot(host[3], session_id=new_command["session_id"], context_digest=new.json()["context_digest"])]})
    _refused(bad, "VOTE_GRANT_SCOPE_MISMATCH", 403)
    assert _snapshot(host[1])["council_sessions"][0] == before["council_sessions"][0]
    assert start.read(changed_client, new_command).json()["ballots"] == []


def test_canonical_order_and_non_authorizing_route_labels(start_host):
    module = _module()
    original = _jurisdiction()
    reordered = module.CouncilJurisdiction(original.topology_revision, original.motion_scope,
        tuple(reversed(original.councils)), tuple(reversed(original.routes)))
    assert reordered.to_payload() == _literal_jurisdiction()
    assert replace(start_host[1].profiles[0], jurisdiction=reordered).digest == replace(
        start_host[1].profiles[0], jurisdiction=original).digest
    for kind in ("ADVERSARIAL", "ORTHOGONAL"):
        tagged = replace(original, motion_scope="GLOBAL_CHANGE",
            routes=original.routes + (module.CouncilRoute("LogosTechne", "Parent", kind),))
        with pytest.raises(DomainInvariantError, match="MOTION_SCOPE_REQUIRES_ESCALATION"):
            tagged.require_decision_scope("LogosTechne")


@pytest.mark.parametrize("change", ["cycle", "dangling-parent", "duplicate-node", "duplicate-route", "self-route",
    "dangling-route", "wrong-escalation", "wrong-delegation", "ancestor-peer", "overlap", "duplicate-scope",
    "unknown-kind", "bool-kind", "extra-key", "authority", "wrong-schema", "unordered", "too-many-nodes"])
def test_invalid_graph_and_wire_shapes_fail_closed(change):
    payload = _literal_jurisdiction()
    scalar_changes = {"cycle": (("councils", 1, "parents"), ["LogosTechne"]),
        "dangling-parent": (("councils", 0, "parents"), ["absent"]),
        "extra-key": (("approved",), True), "authority": (("authority_effect",), "Execute"),
        "wrong-schema": (("schema",), "oegov-council-jurisdiction-v2")}
    if change in scalar_changes:
        path, value = scalar_changes[change]
        target = payload
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
    elif change == "duplicate-node":
        payload["councils"].append(deepcopy(payload["councils"][0]))
    elif change == "duplicate-route":
        payload["routes"].append(deepcopy(payload["routes"][0]))
    elif change in ("self-route", "dangling-route", "wrong-escalation"):
        payload["routes"][0]["target_council_id"] = {"self-route": "LogosTechne", "dangling-route": "absent",
                                                   "wrong-escalation": "Peer"}[change]
    elif change in ("wrong-delegation", "ancestor-peer", "unknown-kind", "bool-kind"):
        payload["routes"][0]["kind"] = {"wrong-delegation": "DELEGATION", "ancestor-peer": "PEER_REVIEW",
                                       "unknown-kind": "EXECUTE", "bool-kind": True}[change]
    elif change == "overlap":
        payload["councils"][0]["can_decide"].append("GLOBAL_CHANGE")
    elif change == "duplicate-scope":
        payload["councils"][0]["can_decide"] *= 2
    elif change == "unordered":
        payload["councils"].reverse()
    else:
        payload["councils"] = [{"council_id": f"c{n:03}", "parents": [], "can_decide": [], "cannot_decide": []}
                               for n in range(129)]
    with pytest.raises(DomainInvariantError):
        _module().CouncilJurisdiction.from_payload(payload)


def test_escalation_cannot_skip_immediate_parent_and_selected_council_must_exist(start_host):
    module = _module()
    chain = (module.CouncilJurisdictionNode("child", parents=("parent",)),
             module.CouncilJurisdictionNode("parent", parents=("root",)), module.CouncilJurisdictionNode("root"))
    with pytest.raises(DomainInvariantError, match="INVALID_COUNCIL_ROUTE_ORIENTATION"):
        module.CouncilJurisdiction("topology", "scope", chain, (module.CouncilRoute("child", "root", "ESCALATION"),))
    missing = module.CouncilJurisdiction("topology", "scope", chain)
    with pytest.raises(DomainInvariantError, match="COUNCIL_MISSING_FROM_JURISDICTION"):
        replace(start_host[1].profiles[0], jurisdiction=missing)


@pytest.mark.parametrize("mutation", ["schema-downgrade", "omitted-jurisdiction", "null-jurisdiction", "changed-scope", "duplicate-key"])
def test_stored_jurisdiction_corruption_is_refused_without_writes(start_host, mutation):
    host = _host(start_host)
    _created(host)
    _vote(host)
    row = _snapshot(host[1])["council_sessions"][0]
    payload = json.loads(row["decision_json"])
    if mutation == "schema-downgrade":
        payload["schema"] = "oegov-standard-decision-v1"
    elif mutation == "omitted-jurisdiction":
        del payload["context"]["jurisdiction"]
    elif mutation == "null-jurisdiction":
        payload["context"]["jurisdiction"] = None
    elif mutation == "changed-scope":
        payload["context"]["jurisdiction"]["motion_scope"] = "GLOBAL_CHANGE"
    raw = _canonical(payload).decode()
    if mutation == "duplicate-key":
        raw = raw.replace('"motion_scope":"LOCAL_CHANGE"', '"motion_scope":"GLOBAL_CHANGE","motion_scope":"LOCAL_CHANGE"')
    with closing(sqlite3.connect(host[1].database_path)) as conn:
        conn.execute("UPDATE council_sessions SET decision_json=? WHERE session_id=?", (raw, host[2]["session_id"]))
        conn.commit()
    before = _snapshot(host[1])
    _refused(start.read(host[0], host[2]), "INVALID_STORED_DECISION", 500)
    assert _snapshot(host[1]) == before


def _continuation_jurisdiction(mode):
    if mode == "remove":
        return None
    original = _jurisdiction()
    if mode == "scope":
        return replace(original, motion_scope="GLOBAL_CHANGE")
    if mode == "topology":
        return replace(original, topology_revision="topology-2")
    return original


@pytest.mark.parametrize("mode", ["same", "remove", "add", "scope", "topology"])
def test_public_resumption_preserves_exact_jurisdiction_and_allows_only_roster_change(start_host, mode):
    host = start_host if mode == "add" else _host(start_host)
    created = _created(host)
    closed = _post(host, "no-quorum", {"context_digest": created["context_digest"],
        "motion_text": start.MOTION, "request_id": "no-quorum-source"})
    assert closed.status_code == 200, closed.text
    profile = replace(host[1].profiles[0], roster_revision="fresh-roster",
        seats=(CouncilSeat("new-seat", Fraction(1)),), jurisdiction=_continuation_jurisdiction(mode))
    config = replace(host[1], profiles=(profile,))
    client = http.client_for(config)
    body = resumption._body(host[2], closed.json(), profile_digest=profile.digest.value)
    before = _snapshot(config)
    response = resumption._resume(client, host[2]["session_id"], body, query=True)
    if mode != "same":
        _refused(response, "RESUMPTION_PROFILE_MISMATCH")
        assert _snapshot(config) == before
        return
    assert response.status_code == 201, response.text
    child = response.json()
    assert child["context"]["jurisdiction"] == _literal_jurisdiction()
    assert child["context"]["roster_revision"] == "fresh-roster" and child["context"]["motion_revision"] == 2
    assert child["context"]["seats"] == [{"seat_id": "new-seat", "weight": [1, 1], "role": "VOTER", "recused": False}]
    assert child["ballots"] == [] and child["status"] == "CONVENED"
    assert _snapshot(config)["council_sessions"][0] == before["council_sessions"][0]
    assert resumption._read(http.client_for(replace(config, profiles=())), child["session_id"]) == child


def test_actual_finalized_v2_review_snapshot_decodes_without_downgrading(start_host):
    host = _host(start_host)
    _created(host)
    _vote(host)
    final = _post(host, "decision", {"motion_text": start.MOTION, "request_id": "review-snapshot"})
    assert final.status_code == 200, final.text
    retained = CouncilReviewSnapshot.from_session(_session(host))
    payload = retained.to_payload()
    before = _snapshot(host[1])
    decoded = action_review_codec._snapshot(deepcopy(payload))
    assert decoded == retained
    assert decoded.decision.context.to_payload() == _literal_context()
    assert decoded.decision.receipt_digest(host[2]["session_id"]).value == final.json()["decree"]["receipt_digest"]
    assert _snapshot(host[1]) == before


@pytest.mark.parametrize("mode", ["remove", "add", "scope", "topology"])
def test_retained_review_comparison_refuses_jurisdiction_change(start_host, mode):
    host = start_host if mode == "add" else _host(start_host)
    _created(host)
    source = _session(host)
    jurisdiction = _continuation_jurisdiction(mode)
    if mode == "scope":
        jurisdiction = replace(jurisdiction, councils=tuple(replace(node, can_decide=("GLOBAL_CHANGE",), cannot_decide=())
            if node.council_id == "LogosTechne" else node for node in jurisdiction.councils))
    profile = replace(host[1].profiles[0], jurisdiction=jurisdiction, roster_revision="independent-roster")
    context = profile.context_for("motion-1", 1, start.MOTION, http.digest("supplied-evidence-reference"))
    grant = replace(host[3], session_id="independent-review", context_digest=context.digest)
    config = replace(host[1], profiles=(profile,), authenticator=ConfiguredVoteAuthenticator((grant,), clock=lambda: http.NOW))
    command = {**host[2], "session_id": grant.session_id, "profile_digest": profile.digest.value}
    reviewing = (http.client_for(config), config, command, grant)
    _created(reviewing)
    _vote(reviewing)
    result = _post(reviewing, "decision", {"motion_text": start.MOTION, "request_id": "independent-final"})
    assert result.status_code == 200, result.text
    snapshot = CouncilReviewSnapshot.from_session(_session(reviewing))
    request = ActionReviewCommand("action", http.digest("attempt"), "DEFER", "Review jurisdiction", None,
        snapshot.session_id, snapshot.decision.context.digest, snapshot.receipt_digest, snapshot.storage_revision)
    before = _snapshot(config)
    with pytest.raises(DomainInvariantError, match="ACTION_REVIEW_SNAPSHOT_MISMATCH"):
        action_review._validate_snapshot(source, request, snapshot, source.storage_revision)
    assert _snapshot(config) == before


@pytest.mark.parametrize("mode", ["same", "remove", "add", "scope", "topology"])
def test_follow_up_preparation_and_context_reconstruction_preserve_jurisdiction(start_host, mode):
    host = start_host if mode == "add" else _host(start_host)
    created = _created(host)
    source = _session(host)
    profile = replace(host[1].profiles[0], roster_revision="follow-up-roster",
        seats=(CouncilSeat("new-seat", Fraction(1)),), jurisdiction=_continuation_jurisdiction(mode))
    spec = ActionFollowUpSpec("new-child", profile.profile_id, profile.digest, "New bounded topic", "next-motion", 1,
        "A distinct new motion", http.digest("new-evidence"))
    command = ActionReviewCommand("action", http.digest("attempt"), "FOLLOW_UP", "Follow up", None,
        "independent-review", http.digest("review-context"), http.digest("review-receipt"), 3, spec)
    # Exercise the production continuation preparation seam without claiming a voted review was admitted.
    before = _snapshot(host[1])
    uow = SqliteGovernanceUnitOfWork(str(host[1].database_path))
    try:
        workflow = CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow)
        if mode != "same":
            with pytest.raises(DomainInvariantError, match="ACTION_FOLLOW_UP_CONTEXT_MISMATCH"):
                workflow._prepare_action_follow_up(source, command, (profile,))
        else:
            child = workflow._prepare_action_follow_up(source, command, (profile,))
            assert child.decision.context.jurisdiction.to_payload() == _literal_jurisdiction()
            assert child.decision.context.roster_revision == "follow-up-roster"
            assert child.decision.context.digest.value != created["context_digest"]
            spec.validate_context(child.decision.context)
            with pytest.raises(DomainInvariantError, match="ACTION_FOLLOW_UP_CONTEXT_MISMATCH"):
                spec.validate_context(replace(child.decision.context, jurisdiction=None))
            assert child.storage_revision == 0 and child.decision.ballots == ()
    finally:
        uow.close()
    assert _snapshot(host[1]) == before


@pytest.mark.parametrize("field", ["parents", "can_decide", "cannot_decide"])
def test_per_node_identifier_tuple_bounds_and_types_are_strict(field):
    module = _module()
    for invalid in (["scope"], ("scope", "scope"), tuple(f"scope-{n}" for n in range(129))):
        with pytest.raises(DomainInvariantError):
            module.CouncilJurisdictionNode("council", **{field: invalid})
    admitted = module.CouncilJurisdictionNode("council", **{field: tuple(f"scope-{n:03}" for n in range(128))})
    assert len(getattr(admitted, field)) == 128


def test_route_count_bound_is_checked_without_inventing_extra_authority():
    module = _module()
    nodes = tuple(module.CouncilJurisdictionNode(f"c{n:02}") for n in range(34))
    routes = tuple(module.CouncilRoute(a.council_id, b.council_id, "ORTHOGONAL")
        for a in nodes for b in nodes if a != b)
    admitted = module.CouncilJurisdiction("topology", "scope", nodes, routes[:1024])
    assert len(admitted.routes) == 1024
    with pytest.raises(DomainInvariantError, match="INVALID_COUNCIL_JURISDICTION"):
        module.CouncilJurisdiction("topology", "scope", nodes, routes[:1025])
