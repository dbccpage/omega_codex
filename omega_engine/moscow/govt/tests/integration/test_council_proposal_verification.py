"""Consumer rechecks of persisted proposal evidence. AuthorityEffect: None."""

import sqlite3
from dataclasses import replace
from datetime import timedelta

import pytest

from omega_engine_governance.domain.council_deliberation.decision import CouncilDecision
from omega_engine_governance.domain.council_deliberation.decision_verification import (
    verify_bound_council_decision,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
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
from omega_engine_governance.tests.integration import test_council_decision_http as http

configured = http.configured


def finalize(client, grants):
    result = client.post(http.BASE + "/votes", headers=http.HEADERS,
                         json={"ballots": [http.ballot(g) for g in grants[:2]]})
    assert result.status_code == 200, result.text
    result = client.post(http.BASE + "/decision", headers=http.HEADERS,
                         json={"motion_text": http.MOTION})
    assert result.status_code == 200, result.text
    return result.json()


def verify(client, context_digest):
    return client.post("/api/councils/meetings/verification", params={"session_id": http.SID},
                       headers=http.HEADERS, json={"context_digest": context_digest})


def stored_row(config):
    with sqlite3.connect(config.database_path) as conn:
        return conn.execute("SELECT * FROM council_sessions WHERE session_id=?", (http.SID,)).fetchone()


def test_reopened_proposal_is_reverified_without_rewriting_history(configured, monkeypatch):
    client, config, grants = configured
    record = finalize(client, grants)
    before = stored_row(config)
    from omega_engine_governance.frontend.api import main

    monkeypatch.setattr(main.app.state, "council_decision_config", config, raising=False)
    from fastapi.testclient import TestClient

    result = verify(TestClient(main.app), record["context_digest"])
    assert result.status_code == 200, result.text
    assert result.json() == {
        "session_id": http.SID, "context_digest": record["context_digest"],
        "receipt_digest": record["decree"]["receipt_digest"],
        "outcome": "SUPPORTED_PROPOSAL", "authority_effect": "None",
    }
    assert result.headers["cache-control"] == "no-store"
    assert stored_row(config) == before


def test_caller_context_and_finalized_state_are_required(configured):
    client, config, grants = configured
    record = http.read(client)
    assert verify(client, record["context_digest"]).json()["detail"]["code"] == "FINALIZED_PROPOSAL_REQUIRED"
    finalize(client, grants)
    before = stored_row(config)
    result = verify(client, "0" * 64)
    assert result.status_code == 409
    assert result.json()["detail"]["code"] == "DECISION_CONTEXT_MISMATCH"
    assert stored_row(config) == before


@pytest.mark.parametrize("invalidity", ["revoked", "expired", "missing"])
def test_current_trust_refuses_old_proposal_without_erasing_it(configured, invalidity):
    client, config, grants = configured
    record = finalize(client, grants)
    if invalidity == "revoked":
        config.authenticator.revoke(grants[0].grant_id)
    else:
        authenticator = ConfiguredVoteAuthenticator(
            () if invalidity == "missing" else grants,
            clock=lambda: http.NOW + timedelta(hours=2),
        )
        config = replace(config, authenticator=authenticator)
    restarted = http.client_for(config)
    before = stored_row(config)
    result = verify(restarted, record["context_digest"])
    assert result.status_code == 403
    assert http.read(restarted) == record
    assert stored_row(config) == before


def test_forged_ballot_with_recomputed_receipt_still_refuses(configured):
    client, config, grants = configured
    record = finalize(client, grants)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        with uow:
            store = SqliteSessionStore(uow)
            session = store.get(http.SID)
            ballots = session.decision.ballots
            session.decision = CouncilDecision(session.decision.context,
                (replace(ballots[0], signature="0" * 64), ballots[1]))
            session.decree.evidence_digest = session.decision.receipt_digest(http.SID)
            store.save(session)
    finally:
        uow.close()
    # Structural history read is still possible; a fresh consumer authenticates the evidence.
    assert client.get(http.BASE + "/decision", headers=http.HEADERS).status_code == 200
    before = stored_row(config)
    result = verify(client, record["context_digest"])
    assert result.status_code == 403
    assert result.json()["detail"]["code"] == "VOTE_AUTHENTICATION_FAILED"
    assert stored_row(config) == before


@pytest.mark.parametrize("headers,status", [({}, 401), ({"Authorization": "Bearer bad"}, 403)])
def test_operator_auth_precedes_reverification_storage(configured, monkeypatch, headers, status):
    client, _, _ = configured
    from omega_engine_governance.frontend.api import council_decisions

    monkeypatch.setattr(council_decisions, "SqliteGovernanceUnitOfWork",
                        lambda *_: pytest.fail("Unauthorized storage access"))
    result = client.post(http.BASE + "/verification", headers=headers, content="invalid secret")
    assert result.status_code == status
    assert "secret" not in result.text


@pytest.mark.parametrize("attack,code", [
    ("session", "BALLOT_SESSION_MISMATCH"), ("motion", "MOTION_CONTENT_MISMATCH"),
    ("context", "DECISION_CONTEXT_MISMATCH"), ("no-auth", "VOTE_AUTHENTICATOR_REQUIRED"),
])
def test_shared_verifier_checks_scope_before_consumption(configured, attack, code):
    client, config, grants = configured
    finalize(client, grants)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        session = SqliteSessionStore(uow).get(http.SID)
    finally:
        uow.close()
    decision = session.decision
    args = dict(session_id=http.SID, expected_context_digest=decision.context.digest,
                motion_text=http.MOTION, authenticator=config.authenticator)
    if attack == "session":
        decision = CouncilDecision(decision.context,
            (replace(decision.ballots[0], session_id="another-session"), decision.ballots[1]))
    elif attack == "motion":
        args["motion_text"] += " changed"
    elif attack == "context":
        args["expected_context_digest"] = http.digest("another context")
    else:
        args["authenticator"] = None
    with pytest.raises(DomainInvariantError, match=code):
        verify_bound_council_decision(decision, **args)
