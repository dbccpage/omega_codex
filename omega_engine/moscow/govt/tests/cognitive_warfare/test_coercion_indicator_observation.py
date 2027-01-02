"""Versioned text observations, exact input refusals, and literal no-authority bounds."""

import json
from dataclasses import FrozenInstanceError, fields

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_governance.anomalon_councils import cognitive_warfare_evaluator
from omega_engine_governance.anomalon_councils.cognitive_warfare_evaluator import (
    CoercionIndicatorObservation,
    CognitiveWarfareEvaluator,
    StructuredTokenMatcher,
)


class StringSubclass(str):
    def lower(self):
        raise AssertionError("Refused strings must not have lower() invoked")

    def strip(self):
        raise AssertionError("Refused strings must not have strip() invoked")


class EqualitySpoofingMeta(type):
    def __eq__(cls, other):
        return True


class EqualitySpoofingString(StringSubclass, metaclass=EqualitySpoofingMeta):
    pass


class CoercibleText:
    def __str__(self):
        raise AssertionError("Refused values must never be coerced to strings")


class ListSubclass(list):
    pass


class TupleSubclass(tuple):
    pass


class EqualitySpoofingList(list, metaclass=EqualitySpoofingMeta):
    def __len__(self):
        raise AssertionError("Refused containers must not have their length observed")

    def __iter__(self):
        raise AssertionError("Refused containers must not be iterated")


class IterableIndicators:
    def __iter__(self):
        raise AssertionError("Refused iterable containers must not be consumed")


def forbid_matcher(*args, **kwargs):
    raise AssertionError("Invalid input must refuse before the matcher is invoked")


def assert_refusal(result, code, message, details=None):
    assert type(result) is Err
    assert type(result.error) is Refusal
    assert result.error.to_dict() == {
        "code": code,
        "message": message,
        "locus": "CognitiveWarfareEvaluator.evaluate_coercion_defense",
        "details": {} if details is None else details,
    }


def assert_observation(result, expected):
    assert type(result) is Ok
    assert type(result.value) is CoercionIndicatorObservation
    assert type(result.value.matched_indicators) is tuple
    assert all(type(item) is str for item in result.value.matched_indicators)
    assert json.dumps(result.value.to_dict(), sort_keys=True).encode(
        "utf-8"
    ) == json.dumps(expected, sort_keys=True).encode("utf-8")


@pytest.mark.parametrize("container", [list, tuple], ids=["list", "tuple"])
@pytest.mark.parametrize(
    ("scenario", "indicators", "expected_matches", "matched"),
    [
        ("ALPHA", ("alpha",), ("alpha",), True),
        (
            "ALPHA beta",
            (" Alpha ", "Beta", "Alpha"),
            (" Alpha ", "Beta", "Alpha"),
            True,
        ),
        ("The proof is verified and this system is safe.", ("alpha",), (), False),
        ("alpha", (), (), False),
        ("alpha", ("", " ", "\t"), (), False),
        ("", ("alpha",), (), False),
        ("a.b", ("a.b",), ("a.b",), True),
        ("axb", ("a.b",), (), False),
    ],
    ids=[
        "case-insensitive",
        "raw-order-and-duplicates",
        "no-match-not-safe",
        "empty-indicators",
        "blank-indicators",
        "empty-scenario",
        "literal-dot",
        "regex-not-expanded",
    ],
)
def test_complete_observation_bytes_follow_only_literal_matcher_results(
    container, scenario, indicators, expected_matches, matched
):
    submitted = container(indicators)
    before = json.dumps(submitted).encode("utf-8")

    result = CognitiveWarfareEvaluator.evaluate_coercion_defense(
        scenario, submitted, "defense:unverified-label"
    )

    assert_observation(
        result,
        {
            "schema_version": "omega.coercion-indicator-observation.v1",
            "status": "INDICATORS_MATCHED" if matched else "NO_INDICATORS_MATCHED",
            "indicator_match_observed": matched,
            "matched_indicators": list(expected_matches),
            "submitted_defense_protocol": "defense:unverified-label",
            "observation_scope": "SUBMITTED_INDICATOR_TEXT_MATCHES_ONLY",
            "semantic_verification": "NOT_PERFORMED",
            "defense_execution": "NOT_PERFORMED",
            "escalation_execution": "NOT_PERFORMED",
            "authority_effect": "None",
        },
    )
    assert json.dumps(submitted).encode("utf-8") == before


@pytest.mark.parametrize(
    "protocol", ["defense:unknown-unregistered-label", ""], ids=["unknown", "empty"]
)
def test_protocol_is_only_an_echoed_label_not_a_license_or_executed_defense(protocol):
    result = CognitiveWarfareEvaluator.evaluate_coercion_defense(
        "alpha", ["alpha"], protocol
    )

    assert_observation(
        result,
        {
            "schema_version": "omega.coercion-indicator-observation.v1",
            "status": "INDICATORS_MATCHED",
            "indicator_match_observed": True,
            "matched_indicators": ["alpha"],
            "submitted_defense_protocol": protocol,
            "observation_scope": "SUBMITTED_INDICATOR_TEXT_MATCHES_ONLY",
            "semantic_verification": "NOT_PERFORMED",
            "defense_execution": "NOT_PERFORMED",
            "escalation_execution": "NOT_PERFORMED",
            "authority_effect": "None",
        },
    )


@pytest.mark.parametrize("invalid", [False, True], ids=["accepted", "refused"])
def test_indicator_bytes_and_shared_references_are_untouched(invalid):
    first = " Alpha "
    second = None if invalid else "Beta"
    indicators = [first, second, first]
    alias = indicators
    before = json.dumps(indicators).encode("utf-8")

    result = CognitiveWarfareEvaluator.evaluate_coercion_defense(
        "alpha beta", indicators, "defense:label"
    )

    if invalid:
        assert_refusal(
            result,
            "INVALID_COERCION_INDICATOR",
            "Each detection indicator must be an exact str.",
            {"indicator_index": "1"},
        )
    else:
        assert type(result) is Ok
        assert result.value.matched_indicators == (" Alpha ", "Beta", " Alpha ")
    assert json.dumps(indicators).encode("utf-8") == before
    assert indicators is alias
    assert indicators[0] is first
    assert indicators[1] is second
    assert indicators[2] is first


@pytest.mark.parametrize(
    "value",
    [
        None,
        True,
        1,
        1.0,
        b"alpha",
        [],
        StringSubclass("alpha"),
        EqualitySpoofingString("alpha"),
        CoercibleText(),
    ],
    ids=[
        "none",
        "bool",
        "int",
        "float",
        "bytes",
        "list",
        "str-subclass",
        "type-equality-spoof",
        "coercible",
    ],
)
@pytest.mark.parametrize("field", ["threat_scenario", "defense_protocol"])
def test_scenario_and_protocol_require_exact_strings_before_any_matching(
    monkeypatch, value, field
):
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)
    submitted = {
        "threat_scenario": "alpha",
        "detection_indicators": ["alpha"],
        "defense_protocol": "defense:label",
    }
    submitted[field] = value

    result = CognitiveWarfareEvaluator.evaluate_coercion_defense(**submitted)

    if field == "threat_scenario":
        assert_refusal(
            result, "INVALID_COERCION_SCENARIO", "threat_scenario must be an exact str."
        )
    else:
        assert_refusal(
            result,
            "INVALID_DEFENSE_PROTOCOL",
            "defense_protocol must be an exact str label.",
        )
    assert submitted[field] is value


@pytest.mark.parametrize(
    "indicators",
    [
        None,
        True,
        "alpha",
        b"alpha",
        {},
        {"alpha"},
        ListSubclass(["alpha"]),
        TupleSubclass(("alpha",)),
        EqualitySpoofingList(["alpha"]),
        IterableIndicators(),
    ],
    ids=[
        "none",
        "bool",
        "string",
        "bytes",
        "dict",
        "set",
        "list-subclass",
        "tuple-subclass",
        "type-equality-spoof",
        "iterable",
    ],
)
def test_only_exact_list_or_tuple_indicators_reach_the_matcher(monkeypatch, indicators):
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)

    result = CognitiveWarfareEvaluator.evaluate_coercion_defense(
        "alpha", indicators, "defense:label"
    )

    assert_refusal(
        result,
        "INVALID_COERCION_INDICATORS",
        "detection_indicators must be an exact list or tuple.",
    )


@pytest.mark.parametrize(
    "value",
    [
        None,
        True,
        1,
        1.0,
        b"alpha",
        [],
        StringSubclass("alpha"),
        EqualitySpoofingString("alpha"),
        CoercibleText(),
    ],
    ids=[
        "none",
        "bool",
        "int",
        "float",
        "bytes",
        "list",
        "str-subclass",
        "type-equality-spoof",
        "coercible",
    ],
)
@pytest.mark.parametrize("index", [0, 1])
def test_every_indicator_is_validated_before_matching(monkeypatch, value, index):
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)
    indicators = ["alpha", "beta"]
    indicators[index] = value

    result = CognitiveWarfareEvaluator.evaluate_coercion_defense(
        "alpha beta", indicators, "defense:label"
    )

    assert_refusal(
        result,
        "INVALID_COERCION_INDICATOR",
        "Each detection indicator must be an exact str.",
        {"indicator_index": str(index)},
    )
    assert indicators[index] is value


def test_empty_scenario_does_not_hide_a_malformed_indicator(monkeypatch):
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)

    result = CognitiveWarfareEvaluator.evaluate_coercion_defense(
        "", ["alpha", None], "defense:label"
    )

    assert_refusal(
        result,
        "INVALID_COERCION_INDICATOR",
        "Each detection indicator must be an exact str.",
        {"indicator_index": "1"},
    )


@pytest.mark.parametrize(
    ("name", "stronger_value"),
    [
        ("schema_version", "omega.coercion-indicator-observation.v2"),
        ("observation_scope", "VERIFIED_THREATS"),
        ("semantic_verification", "PERFORMED"),
        ("defense_execution", "PERFORMED"),
        ("escalation_execution", "PERFORMED"),
        ("authority_effect", "AuthorizesTransition"),
    ],
)
def test_observation_metadata_cannot_be_promoted_through_its_constructor(
    name, stronger_value
):
    constructor_fields = {
        "status": "INDICATORS_MATCHED",
        "indicator_match_observed": True,
        "matched_indicators": ("alpha",),
        "submitted_defense_protocol": "defense:label",
    }
    metadata = {item.name: item for item in fields(CoercionIndicatorObservation)}
    assert metadata[name].init is False

    with pytest.raises(TypeError, match="unexpected keyword argument"):
        CoercionIndicatorObservation(**constructor_fields, **{name: stronger_value})

    observation = CoercionIndicatorObservation(**constructor_fields)
    with pytest.raises(FrozenInstanceError):
        setattr(observation, name, stronger_value)
    assert observation.schema_version == "omega.coercion-indicator-observation.v1"
    assert observation.observation_scope == "SUBMITTED_INDICATOR_TEXT_MATCHES_ONLY"
    assert observation.semantic_verification == "NOT_PERFORMED"
    assert observation.defense_execution == "NOT_PERFORMED"
    assert observation.escalation_execution == "NOT_PERFORMED"
    assert observation.authority_effect == "None"


def test_observation_has_no_legacy_protection_aliases():
    result = CognitiveWarfareEvaluator.evaluate_coercion_defense(
        "alpha", ["alpha"], "defense:label"
    )
    assert type(result) is Ok
    assert not hasattr(cognitive_warfare_evaluator, "CoercionDefenseReceipt")
    for name in (
        "threat_detected",
        "security_escalation",
        "applied_defense",
        "gate_state",
        "mathematical_invariants_compromised",
    ):
        assert name not in result.value.to_dict()
        assert not hasattr(result.value, name)


def test_legacy_invariant_boolean_is_not_a_constructor_compatibility_path():
    with pytest.raises(TypeError, match="unexpected keyword argument"):
        CoercionIndicatorObservation(
            status="INDICATORS_MATCHED",
            indicator_match_observed=True,
            matched_indicators=("alpha",),
            submitted_defense_protocol="defense:label",
            mathematical_invariants_compromised=False,
        )
