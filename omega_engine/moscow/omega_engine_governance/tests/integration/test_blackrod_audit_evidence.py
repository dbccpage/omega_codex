"""Literal evidence for the three bounded Blackrod audit predicates."""

import hashlib
import json
from dataclasses import replace
from datetime import timedelta
from fractions import Fraction

import pytest

from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilSeat,
    DecisionContext,
)
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
    BlackrodAuditResult,
    BlackrodRuleCoverage,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.frontend.api.council_decisions import DecisionApiConfig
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
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import (
    test_council_finalization_retries as finalization,
)
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

PRIME_IDS = ("PRIME_00", "PRIME_01", "PRIME_02", "PRIME_03", "PRIME_04",
             "PRIME_05", "PRIME_06", "PRIME_07", "PRIME_08", "PRIME_09")


def _legacy_session():
    return DeliberationSession(id=Identifier("audit-session"), council_name="LogosTechne",
                               topic="Audit boundary", votes={"A": True, "B": True, "C": True})


def test_bounded_predicates_do_not_claim_canonical_prime_rule_coverage():
    result = BlackrodActiveInterceptor().audit_session_for_ratification(_legacy_session(), "A bounded proposal.")
    assert result.prime_rules_checked == ()
    assert tuple(check.rule_id for check in result.rule_checks) == PRIME_IDS
    assert [(check.status, check.reason) for check in result.rule_checks] == [
        ("NOT_CHECKED", "NO_ADMITTED_PREDICATE_MAPPING")
    ] * 10
    assert [check.predicate_id for check in result.predicate_checks] == [
        "LEGACY_VOTE_COUNT", "FORBIDDEN_TERM_SCREEN", "PRIOR_VETO_ABSENCE"
    ]
    assert [check.status for check in result.predicate_checks] == ["CLEAR"] * 3
    payload = result.to_payload()
    assert payload["scope"] == "THREE_BOUNDED_PREDICATES_ONLY"
    assert payload["canonical_prime_mapping"] == "NOT_ESTABLISHED"
    assert payload["authority_effect"] == "None"


@pytest.mark.parametrize("hedge", ["under declared assumptions", "in this model"])
def test_unrelated_hedge_does_not_bypass_literal_forbidden_term(hedge):
    text = f"This proves every result. Separately, we reason {hedge}."
    result = BlackrodActiveInterceptor().audit_session_for_ratification(_legacy_session(), text)
    assert result.approved is False
    assert result.veto_reason.startswith("CLAIM_DISCIPLINE_BREACH")


def _evidence(check):
    parsed = json.loads(check.evidence_json)
    assert check.evidence_json == json.dumps(parsed, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return parsed


def test_literal_unicode_spans_and_utf8_digest_retain_each_match():
    text = "λ Proves; PROVES. mathematically verifies; disproves."
    result = BlackrodActiveInterceptor().audit_session_for_ratification(_legacy_session(), text)
    lexical = result.predicate_checks[1]
    assert lexical.status == "VIOLATION"
    assert result.decree_digest == hashlib.sha256(text.encode("utf-8")).hexdigest()
    assert _evidence(lexical) == {
        "decree_digest": hashlib.sha256(text.encode("utf-8")).hexdigest(),
        "matcher_version": "blackrod-forbidden-terms-v1", "span_units": "UNICODE_CODE_POINTS",
        "matches": [
            {"term": "proves", "text": "Proves", "start": 2, "end": 8},
            {"term": "proves", "text": "PROVES", "start": 10, "end": 16},
            {"term": "mathematically verifies", "text": "mathematically verifies", "start": 18, "end": 41},
        ],
    }
    for match in _evidence(lexical)["matches"]:
        assert text[match["start"]:match["end"]] == match["text"]


@pytest.mark.parametrize("text", ["This disproves the conjecture.", "unflawless guaranteesx a_proves perfectlyx",
                                 "It mathematically verifiesx a condition."])
def test_forbidden_terms_are_not_arbitrary_substrings(text):
    result = BlackrodActiveInterceptor().audit_session_for_ratification(_legacy_session(), text)
    assert result.approved is True
    assert _evidence(result.predicate_checks[1])["matches"] == []
    assert result.prime_rules_checked == ()


@pytest.mark.parametrize("votes,text,expected_statuses,reason", [
    ({}, "This guarantees a result.", ["VIOLATION"] * 3, "QUORUM_BREACH"),
    ({"A": True, "B": True, "C": True}, "This guarantees a result.",
     ["CLEAR", "VIOLATION", "VIOLATION"], "CLAIM_DISCIPLINE_BREACH"),
    ({"A": True, "B": True, "C": True}, "A bounded proposal.",
     ["CLEAR", "CLEAR", "VIOLATION"], "PRIOR_VETO_ACTIVE"),
])
def test_all_predicates_keep_evidence_while_veto_reason_preserves_precedence(votes, text, expected_statuses, reason):
    session = _legacy_session()
    session.votes = votes
    session.blackrod_veto_reason = "Retained earlier reason λ"
    result = BlackrodActiveInterceptor().audit_session_for_ratification(session, text)
    assert result.approved is False and result.veto_reason.startswith(reason)
    assert [check.status for check in result.predicate_checks] == expected_statuses
    assert _evidence(result.predicate_checks[0]) == {
        "source": "UNAUTHENTICATED_LEGACY_VOTE_COUNT", "session_id": "audit-session",
        "vote_count": len(votes), "min_quorum": 3,
    }
    assert _evidence(result.predicate_checks[1])["decree_digest"] == hashlib.sha256(text.encode()).hexdigest()
    assert _evidence(result.predicate_checks[2]) == {
        "session_id": "audit-session", "prior_veto_reason": "Retained earlier reason λ"
    }


def _weighted_session(path, seat, choice):
    context = DecisionContext(council_id="LogosTechne", roster_revision="weighted-roster",
        seats=(CouncilSeat("A", Fraction(1, 3)), CouncilSeat("B", Fraction(2, 3))),
        motion_id="motion-1", motion_revision=1, motion_digest=http.digest(http.MOTION),
        evidence_digest=http.digest("evidence"), contract_digest=http.digest("contract"),
        policy_id="standard-proposal-v1")
    grant = SeatGrant("grant-1", "principal-1", seat, http.SID, context.digest,
                      http.NOW + timedelta(hours=1), b"independent-audit-test-grant-key-123")
    auth = ConfiguredVoteAuthenticator((grant,), clock=lambda: http.NOW)
    uow = SqliteGovernanceUnitOfWork(str(path))
    try:
        CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow, authenticator=auth).convene_session(
            context.council_id, "Exact fractional quorum", http.SID, context=context, motion_text=http.MOTION)
    finally:
        uow.close()
    client = http.client_for(DecisionApiConfig(path, http.TOKEN, auth))
    response = client.post(http.BASE + "/votes", headers=http.HEADERS, json={"ballots": [http.ballot(grant, choice)]})
    assert response.status_code == 200, response.text
    reopened = SqliteGovernanceUnitOfWork(str(path))
    try:
        return SqliteSessionStore(reopened).get(http.SID)
    finally:
        reopened.close()


@pytest.mark.parametrize("seat,choice,weight,outcome,approved", [
    ("A", "AYE", [1, 3], "NO_QUORUM", False),
    ("B", "NAY", [2, 3], "REJECTED", True),
    ("B", "AYE", [2, 3], "SUPPORTED_PROPOSAL", True),
])
def test_frozen_quorum_evidence_preserves_exact_vote_arithmetic(tmp_path, seat, choice, weight, outcome, approved):
    path = tmp_path / "weighted.sqlite"
    session = _weighted_session(path, seat, choice)
    decision = session.decision
    receipt = decision.receipt_digest(http.SID)
    before = finalization._snapshot(path)
    # Unauthenticated legacy counts cannot alter a context-bearing quorum result.
    session.votes = {f"legacy-{index}": True for index in range(10)}
    result = BlackrodActiveInterceptor(min_quorum=100000).audit_session_for_ratification(session, http.MOTION)
    assert result.approved is approved
    assert result.predicate_checks[0].predicate_id == "FROZEN_DECISION_QUORUM"
    assert _evidence(result.predicate_checks[0]) == {
        "source": "FROZEN_DECISION", "session_id": http.SID,
        "context_digest": decision.context.digest.value,
        "decision_receipt_digest": receipt.value, "policy_id": "standard-proposal-v1",
        "participating_weight": weight, "electorate_weight": [1, 1], "outcome": outcome,
    }
    assert decision.receipt_digest(http.SID) == receipt and decision.outcome == outcome
    assert finalization._snapshot(path) == before


def test_unrelated_hedge_hype_veto_persists_without_changing_supported_vote(tmp_path):
    text = "This proves every result. A separate note operates under declared assumptions."
    path = tmp_path / "hedged.sqlite"
    client, config, grants = finalization._host(path, text)
    finalization._vote(client, grants)
    before = http.read(client)
    response = finalization._finalize(client, text)
    assert response.status_code == 409
    assert response.json() == {"detail": {"code": "BLACKROD_VETO"}}
    after = http.read(http.client_for(config))
    assert after["status"] == "VETOED" and after["decree"] is None
    assert before["outcome"] == after["outcome"] == "SUPPORTED_PROPOSAL"
    assert after["ballots"] == before["ballots"]
    assert after["context_digest"] == before["context_digest"]
    assert after["storage_revision"] == before["storage_revision"] + 1
    reopened = SqliteGovernanceUnitOfWork(str(path))
    try:
        session = SqliteSessionStore(reopened).get(http.SID)
        assert session.blackrod_veto_reason.startswith("CLAIM_DISCIPLINE_BREACH")
        assert session.decision.participating_weight == Fraction(2)
        assert session.decision.aye_weight == Fraction(2)
    finally:
        reopened.close()


@pytest.mark.parametrize("minimum", [True, False, 0, -1, 100001, 3.0, "3"])
def test_minimum_quorum_requires_an_exact_bounded_positive_integer(minimum):
    with pytest.raises(DomainInvariantError) as error:
        BlackrodActiveInterceptor(min_quorum=minimum)
    assert error.value.code == "INVALID_BLACKROD_MIN_QUORUM"


@pytest.mark.parametrize("text", [None, b"A bounded proposal", 42, "unpaired\ud800"])
def test_decree_requires_exact_utf8_text_for_its_digest(text):
    with pytest.raises(DomainInvariantError) as error:
        BlackrodActiveInterceptor().audit_session_for_ratification(_legacy_session(), text)
    assert error.value.code == "INVALID_BLACKROD_DECREE_TEXT"


@pytest.mark.parametrize("changes", [
    {"status": "CLEAR"}, {"status": "VIOLATION"}, {"rule_id": "PRIME_10"},
    {"rule_id": "PRIME_06_CLAIM_DISCIPLINE_AND_ANTI_HYPE"}, {"reason": "SELF_CERTIFIED"},
])
def test_canonical_rule_coverage_cannot_be_promoted_or_relabelled(changes):
    arguments = {"rule_id": "PRIME_00", "status": "NOT_CHECKED",
                 "reason": "NO_ADMITTED_PREDICATE_MAPPING", **changes}
    with pytest.raises(DomainInvariantError) as error:
        BlackrodRuleCoverage(**arguments)
    assert error.value.code == "INVALID_BLACKROD_RULE_COVERAGE"


@pytest.mark.parametrize("variant", ["missing", "duplicate", "reversed", "mutable-list"])
def test_result_requires_exactly_three_named_predicates_in_priority_order(variant):
    result = BlackrodActiveInterceptor().audit_session_for_ratification(_legacy_session(), "A bounded proposal.")
    predicates = result.predicate_checks
    invalid = {"missing": predicates[:2], "duplicate": (predicates[0], predicates[0], predicates[2]),
               "reversed": tuple(reversed(predicates)), "mutable-list": list(predicates)}[variant]
    with pytest.raises(DomainInvariantError) as error:
        replace(result, predicate_checks=invalid)
    assert error.value.code == "INVALID_BLACKROD_AUDIT"


@pytest.mark.parametrize("claimed", [{"approved": True}, {"prime_rules_checked": PRIME_IDS}, {"rule_checks": ()}])
def test_result_constructor_cannot_accept_caller_supplied_approval_or_coverage(claimed):
    result = BlackrodActiveInterceptor().audit_session_for_ratification(_legacy_session(), "A bounded proposal.")
    with pytest.raises(TypeError):
        BlackrodAuditResult(session_id=result.session_id, decree_digest=result.decree_digest,
                            predicate_checks=result.predicate_checks, **claimed)


@pytest.mark.parametrize("evidence", [None, "{}", '{"private":NaN}', '{"private":1,"private":2}'])
def test_predicate_refuses_missing_or_malformed_evidence(evidence):
    check = BlackrodActiveInterceptor().audit_session_for_ratification(
        _legacy_session(), "A bounded proposal."
    ).predicate_checks[0]
    with pytest.raises(DomainInvariantError) as error:
        replace(check, evidence_json=evidence)
    assert error.value.code == "INVALID_BLACKROD_PREDICATE"


@pytest.mark.parametrize("index,field,value", [
    (0, "session_id", "foreign-session"), (1, "decree_digest", "a" * 64),
    (2, "session_id", "foreign-session"),
])
def test_result_refuses_other_session_or_text_evidence(index, field, value):
    result = BlackrodActiveInterceptor().audit_session_for_ratification(_legacy_session(), "A bounded proposal.")
    original = result.predicate_checks[index]
    evidence = {**_evidence(original), field: value}
    replacement = replace(original, evidence_json=json.dumps(evidence, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
    rows = list(result.predicate_checks)
    rows[index] = replacement
    with pytest.raises(DomainInvariantError) as error:
        replace(result, predicate_checks=tuple(rows))
    assert error.value.code == "INVALID_BLACKROD_AUDIT"
