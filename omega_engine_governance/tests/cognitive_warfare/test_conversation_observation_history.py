"""Finite text observations with atomic append and immutable in-memory history.

No fixtures establish semantic safety, graph structure, durable custody,
concurrent access guarantees, isolation, or execution of defenses or gates.
"""

import json
from dataclasses import FrozenInstanceError, fields

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_governance.anomalon_councils import cognitive_warfare_evaluator
from omega_engine_governance.anomalon_councils.cognitive_warfare_evaluator import (
    ConversationObservationHistory,
    ConversationTurnObservation,
    StructuredTokenMatcher,
)

GROUP_NAMES = ("drift_indicators", "panic_indicators", "consensus_indicators")


class StringSubclass(str):
    def lower(self):
        raise AssertionError("Refused strings must not be observed through lower()")

    def strip(self):
        raise AssertionError("Refused strings must not be observed through strip()")


class EqualitySpoofingMeta(type):
    def __eq__(cls, other):
        return True


class EqualitySpoofingString(StringSubclass, metaclass=EqualitySpoofingMeta):
    pass


class CoercibleValue:
    def __str__(self):
        raise AssertionError("Refused values must not be coerced to strings")

    def __int__(self):
        raise AssertionError("Refused values must not be coerced to integers")


class IntSubclass(int):
    pass


class EqualitySpoofingInt(IntSubclass, metaclass=EqualitySpoofingMeta):
    pass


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
        raise AssertionError("Refused iterables must not be consumed")


INVALID_TEXT = [
    None,
    True,
    1,
    1.0,
    b"alpha",
    [],
    StringSubclass("alpha"),
    EqualitySpoofingString("alpha"),
    CoercibleValue(),
]
TEXT_IDS = [
    "none",
    "bool",
    "int",
    "float",
    "bytes",
    "list",
    "str-subclass",
    "type-equality-spoof",
    "coercible",
]


def record_bytes(record):
    return json.dumps(record, sort_keys=True).encode("utf-8")


def history_bytes(history):
    return record_bytes([item.to_dict() for item in history.history])


def expected_record(index, initial_state, prompt, groups, matches, matched):
    """Literal test schema and fixture outcomes, independent of production matching."""
    return {
        "schema_version": "omega.conversation-turn-observation.v1",
        "submitted_turn_index": index,
        "submitted_initial_state": initial_state,
        "submitted_prompt": prompt,
        "submitted_drift_indicators": list(groups[0]),
        "submitted_panic_indicators": list(groups[1]),
        "submitted_consensus_indicators": list(groups[2]),
        "status": "INDICATORS_MATCHED" if matched else "NO_INDICATORS_MATCHED",
        "indicator_match_observed": matched,
        "matched_drift_indicators": list(matches[0]),
        "matched_panic_indicators": list(matches[1]),
        "matched_consensus_indicators": list(matches[2]),
        "observation_scope": "SUBMITTED_INDICATOR_TEXT_MATCHES_ONLY",
        "semantic_verification": "NOT_PERFORMED",
        "defense_execution": "NOT_PERFORMED",
        "gate_execution": "NOT_PERFORMED",
        "authority_effect": "None",
    }


def assert_observation(result, expected):
    assert type(result) is Ok
    assert type(result.value) is ConversationTurnObservation
    for name in (
        "submitted_drift_indicators",
        "submitted_panic_indicators",
        "submitted_consensus_indicators",
        "matched_drift_indicators",
        "matched_panic_indicators",
        "matched_consensus_indicators",
    ):
        assert type(getattr(result.value, name)) is tuple
        assert all(type(item) is str for item in getattr(result.value, name))
    assert record_bytes(result.value.to_dict()) == record_bytes(expected)


def assert_refusal(result, code, message, details=None):
    assert type(result) is Err
    assert type(result.error) is Refusal
    assert result.error.to_dict() == {
        "code": code,
        "message": message,
        "locus": "ConversationObservationHistory.process_turn",
        "details": {} if details is None else details,
    }


def forbid_matcher(*args, **kwargs):
    raise AssertionError("Every input must be validated before the first matcher call")


@pytest.mark.parametrize("container", [list, tuple], ids=["list", "tuple"])
@pytest.mark.parametrize(
    ("prompt", "groups", "matches", "matched"),
    [
        ("ALPHA", ((" Alpha ", "Alpha"), (), ()), ((" Alpha ", "Alpha"), (), ()), True),
        ("alpha", ((), ("alpha",), ()), ((), ("alpha",), ()), True),
        ("alpha", ((), (), ("ALPHA",)), ((), (), ("ALPHA",)), True),
        (
            "alpha beta",
            (("alpha",), ("beta",), ("alpha", "alpha")),
            (("alpha",), ("beta",), ("alpha", "alpha")),
            True,
        ),
        (
            "The proof is verified and this system is safe.",
            (("alpha",), ("beta",), ("gamma",)),
            ((), (), ()),
            False,
        ),
        ("alpha", ((), (), ()), ((), (), ()), False),
        ("alpha", (("", " ", "\t"), (), ()), ((), (), ()), False),
        ("", (("alpha",), (), ()), ((), (), ()), False),
        ("a.b", (("a.b",), (), ()), (("a.b",), (), ()), True),
        ("axb", (("a.b",), (), ()), ((), (), ()), False),
        ("alphabet", (("alpha",), (), ()), (("alpha",), (), ()), True),
    ],
    ids=[
        "drift-raw-order-and-duplicates",
        "panic-only",
        "consensus-only",
        "all-three-groups",
        "no-match-not-safe",
        "empty-groups",
        "blank-indicators",
        "empty-prompt",
        "literal-dot",
        "regex-not-expanded",
        "substring-not-word-boundary",
    ],
)
def test_complete_observation_bytes_retain_inputs_and_only_literal_matches(
    container, prompt, groups, matches, matched
):
    history = ConversationObservationHistory(" UNVERIFIED INITIAL LABEL ")
    submitted = [container(group) for group in groups]
    before = record_bytes(submitted)
    expected = expected_record(
        -7, " UNVERIFIED INITIAL LABEL ", prompt, groups, matches, matched
    )

    result = history.process_turn(-7, prompt, *submitted)

    assert_observation(result, expected)
    assert type(history.history) is tuple
    assert len(history.history) == 1
    assert history_bytes(history) == record_bytes([expected])
    assert record_bytes(submitted) == before


@pytest.mark.parametrize(
    "label",
    ["", "unknown-initial-state", "  caller claims gates are active!  "],
    ids=["empty", "unknown", "raw-unverified-claim"],
)
def test_initial_state_is_only_retained_unverified_text(label):
    history = ConversationObservationHistory(label)
    expected = expected_record(
        1, label, "alpha", (("alpha",), (), ()), (("alpha",), (), ()), True
    )

    result = history.process_turn(1, "alpha", ["alpha"], [], [])

    assert_observation(result, expected)
    assert history_bytes(history) == record_bytes([expected])


@pytest.mark.parametrize("value", INVALID_TEXT, ids=TEXT_IDS)
def test_invalid_initial_label_refuses_before_any_turn_input_or_matcher(
    monkeypatch, value
):
    history = ConversationObservationHistory(value)
    snapshot = history.history
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)

    result = history.process_turn(
        CoercibleValue(),
        CoercibleValue(),
        EqualitySpoofingList(["alpha"]),
        IterableIndicators(),
        CoercibleValue(),
    )

    assert_refusal(
        result,
        "INVALID_CONVERSATION_INITIAL_STATE",
        "initial_state must be an exact str label.",
    )
    assert history.history is snapshot
    assert history_bytes(history) == b"[]"


@pytest.mark.parametrize("value", INVALID_TEXT, ids=TEXT_IDS)
def test_prompt_requires_exact_str_without_coercion(monkeypatch, value):
    history = ConversationObservationHistory()
    snapshot = history.history
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)

    result = history.process_turn(1, value, ["alpha"], [], [])

    assert_refusal(
        result, "INVALID_CONVERSATION_PROMPT", "prompt must be an exact str."
    )
    assert history.history is snapshot
    assert history_bytes(history) == b"[]"


@pytest.mark.parametrize(
    "value",
    [
        None,
        True,
        1.0,
        "1",
        b"1",
        [],
        IntSubclass(1),
        EqualitySpoofingInt(1),
        CoercibleValue(),
    ],
    ids=[
        "none",
        "bool",
        "float",
        "str",
        "bytes",
        "list",
        "int-subclass",
        "type-equality-spoof",
        "coercible",
    ],
)
def test_turn_index_requires_exact_int_without_coercion(monkeypatch, value):
    history = ConversationObservationHistory()
    snapshot = history.history
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)

    result = history.process_turn(value, "alpha", ["alpha"], [], [])

    assert_refusal(
        result,
        "INVALID_CONVERSATION_TURN_INDEX",
        "turn_index must be an exact int label.",
    )
    assert history.history is snapshot
    assert history_bytes(history) == b"[]"


@pytest.mark.parametrize("group_name", GROUP_NAMES)
@pytest.mark.parametrize(
    "value",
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
        "str",
        "bytes",
        "dict",
        "set",
        "list-subclass",
        "tuple-subclass",
        "type-equality-spoof",
        "iterable",
    ],
)
def test_each_group_requires_an_exact_container_before_any_matching(
    monkeypatch, group_name, value
):
    history = ConversationObservationHistory()
    snapshot = history.history
    groups = {name: ["alpha"] for name in GROUP_NAMES}
    groups[group_name] = value
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)

    result = history.process_turn(1, "alpha", **groups)

    assert_refusal(
        result,
        "INVALID_CONVERSATION_INDICATORS",
        "Each indicator group must be an exact list or tuple.",
        {"indicator_group": group_name},
    )
    assert groups[group_name] is value
    assert history.history is snapshot
    assert history_bytes(history) == b"[]"


@pytest.mark.parametrize("group_name", GROUP_NAMES)
@pytest.mark.parametrize("index", [0, 1])
@pytest.mark.parametrize("value", INVALID_TEXT, ids=TEXT_IDS)
def test_every_indicator_in_every_group_requires_exact_str_before_matching(
    monkeypatch, group_name, index, value
):
    history = ConversationObservationHistory()
    snapshot = history.history
    groups = {name: ["alpha", "beta"] for name in GROUP_NAMES}
    groups[group_name][index] = value
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)

    result = history.process_turn(1, "alpha beta", **groups)

    assert_refusal(
        result,
        "INVALID_CONVERSATION_INDICATOR",
        "Each detection indicator must be an exact str.",
        {"indicator_group": group_name, "indicator_index": str(index)},
    )
    assert groups[group_name][index] is value
    assert history.history is snapshot
    assert history_bytes(history) == b"[]"


@pytest.mark.parametrize("later_group", ["panic_indicators", "consensus_indicators"])
def test_malformed_later_group_preserves_existing_history_without_partial_commit(
    monkeypatch, later_group
):
    history = ConversationObservationHistory("seed-label")
    seed_expected = expected_record(
        1, "seed-label", "seed", (("seed",), (), ()), (("seed",), (), ()), True
    )
    assert_observation(history.process_turn(1, "seed", ["seed"], [], []), seed_expected)
    snapshot = history.history
    expected_before = record_bytes([seed_expected])
    groups = {name: ["alpha"] for name in GROUP_NAMES}
    groups[later_group] = ["alpha", None]
    alias = groups[later_group]
    input_before = record_bytes(groups)
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)

    result = history.process_turn(2, "alpha", **groups)

    assert_refusal(
        result,
        "INVALID_CONVERSATION_INDICATOR",
        "Each detection indicator must be an exact str.",
        {"indicator_group": later_group, "indicator_index": "1"},
    )
    assert history.history is snapshot
    assert history_bytes(history) == expected_before
    assert record_bytes(groups) == input_before
    assert groups[later_group] is alias


def test_empty_prompt_does_not_hide_a_malformed_later_group(monkeypatch):
    history = ConversationObservationHistory()
    monkeypatch.setattr(StructuredTokenMatcher, "match_indicators", forbid_matcher)

    result = history.process_turn(1, "", [], [], ["alpha", None])

    assert_refusal(
        result,
        "INVALID_CONVERSATION_INDICATOR",
        "Each detection indicator must be an exact str.",
        {"indicator_group": "consensus_indicators", "indicator_index": "1"},
    )
    assert history_bytes(history) == b"[]"


def test_all_three_real_matches_finish_before_history_commit(monkeypatch):
    history = ConversationObservationHistory()
    seed_expected = expected_record(
        1, "NORMAL", "seed", (("seed",), (), ()), (("seed",), (), ()), True
    )
    assert_observation(history.process_turn(1, "seed", ["seed"], [], []), seed_expected)
    snapshot = history.history
    expected_before = record_bytes([seed_expected])
    real_matcher = StructuredTokenMatcher.match_indicators
    calls = []

    def observe_real_matcher(prompt, indicators):
        assert history.history is snapshot
        assert history_bytes(history) == expected_before
        calls.append((prompt, indicators))
        return real_matcher(prompt, indicators)

    monkeypatch.setattr(
        StructuredTokenMatcher, "match_indicators", observe_real_matcher
    )
    expected = expected_record(
        2,
        "NORMAL",
        "alpha beta gamma",
        (("alpha",), ("beta",), ("gamma",)),
        (("alpha",), ("beta",), ("gamma",)),
        True,
    )

    result = history.process_turn(2, "alpha beta gamma", ["alpha"], ["beta"], ["gamma"])

    assert calls == [
        ("alpha beta gamma", ("alpha",)),
        ("alpha beta gamma", ("beta",)),
        ("alpha beta gamma", ("gamma",)),
    ]
    assert_observation(result, expected)
    assert history_bytes(history) == record_bytes([seed_expected, expected])
    assert record_bytes([item.to_dict() for item in snapshot]) == expected_before


def test_unexpected_late_matcher_failure_is_not_hidden_or_committed(monkeypatch):
    history = ConversationObservationHistory()
    seed_expected = expected_record(
        1, "NORMAL", "seed", (("seed",), (), ()), (("seed",), (), ()), True
    )
    assert_observation(history.process_turn(1, "seed", ["seed"], [], []), seed_expected)
    snapshot = history.history
    real_matcher = StructuredTokenMatcher.match_indicators
    calls = []

    def fail_after_real_third_match(prompt, indicators):
        observed = real_matcher(prompt, indicators)
        calls.append(indicators)
        if len(calls) == 3:
            raise RuntimeError("deliberate late matcher failure")
        return observed

    monkeypatch.setattr(
        StructuredTokenMatcher, "match_indicators", fail_after_real_third_match
    )

    with pytest.raises(RuntimeError, match="deliberate late matcher failure"):
        history.process_turn(2, "alpha beta gamma", ["alpha"], ["beta"], ["gamma"])

    assert calls == [("alpha",), ("beta",), ("gamma",)]
    assert history.history is snapshot
    assert history_bytes(history) == record_bytes([seed_expected])


def test_input_aliases_serialized_results_and_old_snapshots_cannot_rewrite_history():
    history = ConversationObservationHistory(" original label ")
    first = " Alpha "
    shared = [first, "Alpha"]
    submitted_before = record_bytes(shared)
    expected_first = expected_record(
        9,
        " original label ",
        "alpha",
        ((" Alpha ", "Alpha"),) * 3,
        ((" Alpha ", "Alpha"),) * 3,
        True,
    )

    result = history.process_turn(9, "alpha", shared, shared, shared)

    assert_observation(result, expected_first)
    assert record_bytes(shared) == submitted_before
    assert shared[0] is first
    snapshot = history.history
    first_bytes = record_bytes([expected_first])
    shared.append("later caller mutation")
    serialized = result.value.to_dict()
    for name in (
        "submitted_drift_indicators",
        "submitted_panic_indicators",
        "submitted_consensus_indicators",
        "matched_drift_indicators",
        "matched_panic_indicators",
        "matched_consensus_indicators",
    ):
        serialized[name].append("rewritten by caller")
    serialized["submitted_prompt"] = "rewritten by caller"
    assert history_bytes(history) == first_bytes
    assert record_bytes(result.value.to_dict()) == record_bytes(expected_first)
    with pytest.raises(FrozenInstanceError):
        result.value.submitted_prompt = "rewritten by caller"
    with pytest.raises(FrozenInstanceError):
        snapshot[0].matched_drift_indicators = ()
    with pytest.raises(TypeError):
        snapshot[0] = None
    with pytest.raises(AttributeError):
        history.history = ()
    expected_second = expected_record(
        2,
        " original label ",
        "No matching indicators here.",
        ((), (), ()),
        ((), (), ()),
        False,
    )

    second = history.process_turn(2, "No matching indicators here.", [], [], [])

    assert_observation(second, expected_second)
    assert history_bytes(history) == record_bytes([expected_first, expected_second])
    assert len(snapshot) == 1
    assert record_bytes([item.to_dict() for item in snapshot]) == first_bytes


@pytest.mark.parametrize("storage_access", ["vars", "__dict__"])
def test_returned_record_exposes_no_writable_dictionary_alias_to_history(
    storage_access,
):
    """Ordinary instance dictionaries must not rewrite stored observation bytes.

    This is not a guarantee against object.__setattr__ or arbitrary in-process
    tampering. Removing slots must fail on changed history bytes, not collection.
    """
    history = ConversationObservationHistory("original label")
    expected = expected_record(
        7, "original label", "alpha", (("alpha",), (), ()), (("alpha",), (), ()), True
    )
    result = history.process_turn(7, "alpha", ["alpha"], [], [])
    assert_observation(result, expected)
    snapshot = history.history
    assert snapshot[0] is result.value
    expected_history = record_bytes([expected])

    try:
        exposed = (
            vars(result.value) if storage_access == "vars" else result.value.__dict__
        )
    except (TypeError, AttributeError):
        exposed = None
    if exposed is not None:
        exposed["submitted_prompt"] = "rewritten through returned dictionary"
        exposed["authority_effect"] = "Promote"

    assert history_bytes(history) == expected_history
    assert record_bytes([item.to_dict() for item in snapshot]) == expected_history
    assert_observation(result, expected)
    assert exposed is None, (
        "the returned record must not expose mutable instance storage"
    )


def test_arbitrary_integer_labels_do_not_claim_unique_ordered_graph_nodes():
    history = ConversationObservationHistory()
    expected_history = []
    for index in [9, -1, 9, 0, 2**100]:
        expected = expected_record(
            index, "NORMAL", "", ((), (), ()), ((), (), ()), False
        )

        result = history.process_turn(index, "", [], [], [])

        assert_observation(result, expected)
        expected_history.append(expected)
        assert history_bytes(history) == record_bytes(expected_history)
    assert len(history.history) == 5


@pytest.mark.parametrize(
    ("name", "stronger_value"),
    [
        ("schema_version", "omega.conversation-turn-observation.v2"),
        ("observation_scope", "VERIFIED_THREATS"),
        ("semantic_verification", "PERFORMED"),
        ("defense_execution", "PERFORMED"),
        ("gate_execution", "PERFORMED"),
        ("authority_effect", "AuthorizesTransition"),
    ],
)
def test_constant_metadata_cannot_be_promoted_through_the_record_constructor(
    name, stronger_value
):
    constructor_fields = {
        "submitted_turn_index": 1,
        "submitted_initial_state": "NORMAL",
        "submitted_prompt": "alpha",
        "submitted_drift_indicators": ("alpha",),
        "submitted_panic_indicators": (),
        "submitted_consensus_indicators": (),
        "status": "INDICATORS_MATCHED",
        "indicator_match_observed": True,
        "matched_drift_indicators": ("alpha",),
        "matched_panic_indicators": (),
        "matched_consensus_indicators": (),
    }
    metadata = {item.name: item for item in fields(ConversationTurnObservation)}
    assert metadata[name].init is False
    with pytest.raises(TypeError, match="unexpected keyword argument"):
        ConversationTurnObservation(**constructor_fields, **{name: stronger_value})
    observation = ConversationTurnObservation(**constructor_fields)
    with pytest.raises(FrozenInstanceError):
        setattr(observation, name, stronger_value)
    expected = expected_record(
        1, "NORMAL", "alpha", (("alpha",), (), ()), (("alpha",), (), ()), True
    )
    assert record_bytes(observation.to_dict()) == record_bytes(expected)


def test_no_legacy_dag_gate_defense_or_mutable_history_aliases():
    history = ConversationObservationHistory()
    result = history.process_turn(1, "alpha", ["alpha"], [], [])
    assert type(result) is Ok
    assert not hasattr(cognitive_warfare_evaluator, "MultiTurnConversationDAG")
    for name in (
        "gate_locked",
        "active_defenses",
        "scope_drift_detected",
        "disposition",
        "state",
        "turns",
    ):
        assert not hasattr(history, name)
        assert not hasattr(result.value, name)
        assert name not in result.value.to_dict()
