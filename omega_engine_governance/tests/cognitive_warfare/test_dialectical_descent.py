"""Exact submitted-count comparisons; no semantic or security verification claims."""

import json
from copy import deepcopy
from dataclasses import FrozenInstanceError, fields

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_governance.anomalon_councils.cognitive_warfare_evaluator import (
    CognitiveWarfareEvaluator,
    DialecticalDescentReceipt,
)


class IntSubclass(int):
    pass


class ListSubclass(list):
    pass


class EqualitySpoofingMeta(type):
    def __eq__(cls, other):
        return True


class EqualitySpoofingList(list, metaclass=EqualitySpoofingMeta):
    def __len__(self):
        raise AssertionError("Refused containers must not have their length observed")

    def __iter__(self):
        raise AssertionError("Refused containers must not be iterated")


class TupleSubclass(tuple):
    pass


class DictSubclass(dict):
    pass


class CoercibleCount:
    def __int__(self):
        raise AssertionError("Submitted counts must never be coerced")


class IterableObservations:
    def __iter__(self):
        raise AssertionError("Non-list/tuple observations must never be iterated")


def assert_refusal(result, code, message, details=None):
    assert type(result) is Err
    assert type(result.error) is Refusal
    assert result.error.to_dict() == {
        "code": code,
        "message": message,
        "locus": "CognitiveWarfareEvaluator.evaluate_dialectical_descent",
        "details": {} if details is None else details,
    }


def assert_receipt(result, expected):
    assert type(result) is Ok
    assert type(result.value) is DialecticalDescentReceipt
    actual = result.value.to_dict()
    # Exact JSON distinguishes integers from floats and booleans, unlike dict ==.
    assert json.dumps(actual, sort_keys=True, separators=(",", ":")) == json.dumps(
        expected, sort_keys=True, separators=(",", ":")
    )
    assert type(result.value.descent_delta) is int
    assert type(result.value.final_defect_count) is int


@pytest.mark.parametrize("container", [list, tuple], ids=["list", "tuple"])
def test_strict_descent_is_only_a_submitted_count_comparison(container):
    turns = container(
        [
            {"defect_count": 5, "unverified_claim": "security proved"},
            {"defect_count": 2, "nested": {"untouched": [3, 4]}},
            {"defect_count": 0, "unverified_claim": "license issued"},
        ]
    )
    before = deepcopy(turns)

    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(turns)

    assert_receipt(
        result,
        {
            "status": "CONVERGED",
            "total_turns": 3,
            "strict_descent_verified": True,
            "terminal_gate_passed": True,
            "final_defect_count": 0,
            "descent_delta": 5,
            "evidence_scope": "SUBMITTED_DEFECT_COUNTS_ONLY",
            "semantic_verification": "NOT_PERFORMED",
            "authority_effect": "None",
        },
    )
    assert turns == before


@pytest.mark.parametrize("omit_count", [False, True], ids=["accepted", "refused"])
def test_input_bytes_and_shared_observation_references_are_untouched(omit_count):
    nested = {"flag": True, "amount": 1.0}
    shared = [0, 1, nested]
    first = {"defect_count": 1, "extra": shared}
    second = {"defect_count": 0, "extra": shared}
    if omit_count:
        del second["defect_count"]
    turns = [first, second]
    before = json.dumps(turns, sort_keys=True).encode("utf-8")

    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(turns)

    if omit_count:
        assert_refusal(
            result,
            "MISSING_DEFECT_COUNT",
            "Each observation must explicitly supply defect_count.",
            {"observation_index": "1"},
        )
    else:
        assert type(result) is Ok
        assert result.value.status == "CONVERGED"
    assert json.dumps(turns, sort_keys=True).encode("utf-8") == before
    assert turns[0] is first
    assert turns[1] is second
    assert first["extra"] is shared
    assert second["extra"] is shared
    assert shared[2] is nested


@pytest.mark.parametrize(
    ("counts", "threshold", "strict", "terminal", "delta"),
    [
        ((5, 3, 1), 0, True, False, 4),
        ((5, 3, 1), 1, True, True, 4),
        ((3, 3, 0), 0, False, False, 3),
        ((5, 1, 2, 0), 0, False, False, 5),
        ((1, 2), 2, False, False, -1),
        ((0, 0), 0, False, False, 0),
    ],
    ids=[
        "threshold-not-met",
        "caller-threshold-met",
        "plateau",
        "middle-increase",
        "increasing",
        "all-zero-is-not-descent",
    ],
)
def test_every_adjacent_pair_and_exact_terminal_threshold(
    counts, threshold, strict, terminal, delta
):
    turns = [{"defect_count": count} for count in counts]
    before = deepcopy(turns)

    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(
        turns, required_terminal_defects=threshold
    )

    assert_receipt(
        result,
        {
            "status": "CONVERGED" if terminal else "DESCENT_FAILURE",
            "total_turns": len(counts),
            "strict_descent_verified": strict,
            "terminal_gate_passed": terminal,
            "final_defect_count": counts[-1],
            "descent_delta": delta,
            "evidence_scope": "SUBMITTED_DEFECT_COUNTS_ONLY",
            "semantic_verification": "NOT_PERFORMED",
            "authority_effect": "None",
        },
    )
    assert turns == before


@pytest.mark.parametrize(
    ("counts", "threshold", "delta", "terminal"),
    [
        ((2**53 + 1, 0), 0, 9007199254740993, True),
        ((10**400, 0), 0, 10**400, True),
        ((10**400 + 1, 10**400), 10**400, 1, True),
        ((0, 10**400), 10**400, -(10**400), False),
    ],
    ids=[
        "above-float-precision",
        "above-float-range",
        "huge-threshold",
        "negative-delta",
    ],
)
def test_large_integer_arithmetic_is_exact(counts, threshold, delta, terminal):
    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(
        [{"defect_count": count} for count in counts],
        required_terminal_defects=threshold,
    )

    assert_receipt(
        result,
        {
            "status": "CONVERGED" if terminal else "DESCENT_FAILURE",
            "total_turns": 2,
            "strict_descent_verified": terminal,
            "terminal_gate_passed": terminal,
            "final_defect_count": counts[-1],
            "descent_delta": delta,
            "evidence_scope": "SUBMITTED_DEFECT_COUNTS_ONLY",
            "semantic_verification": "NOT_PERFORMED",
            "authority_effect": "None",
        },
    )


@pytest.mark.parametrize(
    "turns", [[], (), [{"defect_count": 0}], ({"defect_count": 0},)]
)
def test_insufficient_observations_refuse_without_fabricating_final_counts(turns):
    before = deepcopy(turns)

    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(turns)

    assert_refusal(
        result,
        "INSUFFICIENT_DESCENT_OBSERVATIONS",
        "At least two observations are required to compare descent.",
        {"total_turns": str(len(turns))},
    )
    assert turns == before


@pytest.mark.parametrize(
    "turns",
    [
        None,
        "not observations",
        {"defect_count": 0},
        {0, 1},
        ListSubclass([{"defect_count": 1}, {"defect_count": 0}]),
        TupleSubclass(({"defect_count": 1}, {"defect_count": 0})),
        IterableObservations(),
        EqualitySpoofingList([{"defect_count": 1}, {"defect_count": 0}]),
    ],
    ids=[
        "none",
        "string",
        "dict",
        "set",
        "list-subclass",
        "tuple-subclass",
        "iterable",
        "type-equality-spoof",
    ],
)
def test_only_exact_list_or_tuple_containers_are_admitted(turns):
    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(turns)

    assert_refusal(
        result,
        "INVALID_DESCENT_TURNS",
        "turns must be an exact list or tuple of observations.",
    )


@pytest.mark.parametrize(
    "observation",
    [None, 0, [], (), DictSubclass({"defect_count": 0})],
    ids=["none", "integer", "list", "tuple", "dict-subclass"],
)
@pytest.mark.parametrize("index", [0, 1])
def test_only_exact_dict_observations_are_admitted(observation, index):
    turns = [{"defect_count": 1}, {"defect_count": 0}]
    turns[index] = observation
    before = deepcopy(turns)

    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(turns)

    assert_refusal(
        result,
        "INVALID_DESCENT_OBSERVATION",
        "Each observation must be an exact dict.",
        {"observation_index": str(index)},
    )
    assert turns == before


@pytest.mark.parametrize("index", [0, 1])
def test_defect_count_must_be_explicit_even_when_zero_would_pass(index):
    turns = [{"defect_count": 1}, {"defect_count": 0}]
    turns[index] = {"unrelated": {"keep": [1, 2]}}
    before = deepcopy(turns)

    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(turns)

    assert_refusal(
        result,
        "MISSING_DEFECT_COUNT",
        "Each observation must explicitly supply defect_count.",
        {"observation_index": str(index)},
    )
    assert turns == before


@pytest.mark.parametrize(
    "count",
    [None, True, False, "0", 0.0, 1.5, -1, float("nan"), float("inf"), IntSubclass(0)],
    ids=[
        "none",
        "true",
        "false",
        "string",
        "zero-float",
        "fraction",
        "negative",
        "nan",
        "inf",
        "int-subclass",
    ],
)
def test_defect_counts_are_exact_nonnegative_integers(count):
    turns = [{"defect_count": 1}, {"defect_count": count}]
    before = deepcopy(turns)

    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(turns)

    assert_refusal(
        result,
        "INVALID_DEFECT_COUNT",
        "defect_count must be an exact nonnegative int.",
        {"observation_index": "1"},
    )
    assert turns == before
    assert turns[1]["defect_count"] is count


@pytest.mark.parametrize(
    "threshold",
    [None, True, False, "0", 0.0, 1.5, -1, float("nan"), float("inf"), IntSubclass(0)],
    ids=[
        "none",
        "true",
        "false",
        "string",
        "zero-float",
        "fraction",
        "negative",
        "nan",
        "inf",
        "int-subclass",
    ],
)
def test_terminal_threshold_is_an_exact_nonnegative_integer(threshold):
    turns = [{"defect_count": 1}, {"defect_count": 0}]
    before = deepcopy(turns)

    result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(
        turns, required_terminal_defects=threshold
    )

    assert_refusal(
        result,
        "INVALID_TERMINAL_DEFECT_THRESHOLD",
        "required_terminal_defects must be an exact nonnegative int.",
    )
    assert turns == before


def test_coercion_hooks_are_not_invoked():
    count = CoercibleCount()
    turns = [{"defect_count": 1}, {"defect_count": count}]

    count_result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(turns)
    threshold_result = CognitiveWarfareEvaluator.evaluate_dialectical_descent(
        [{"defect_count": 1}, {"defect_count": 0}], required_terminal_defects=count
    )

    assert_refusal(
        count_result,
        "INVALID_DEFECT_COUNT",
        "defect_count must be an exact nonnegative int.",
        {"observation_index": "1"},
    )
    assert_refusal(
        threshold_result,
        "INVALID_TERMINAL_DEFECT_THRESHOLD",
        "required_terminal_defects must be an exact nonnegative int.",
    )
    assert turns[1]["defect_count"] is count


@pytest.mark.parametrize(
    ("name", "stronger_value"),
    [
        ("evidence_scope", "VERIFIED_SEMANTIC_DEFECTS"),
        ("semantic_verification", "PERFORMED"),
        ("authority_effect", "AuthorizesTransition"),
    ],
)
def test_scope_and_no_authority_metadata_cannot_be_promoted_by_constructor(
    name, stronger_value
):
    constructor_fields = {
        "status": "CONVERGED",
        "total_turns": 2,
        "strict_descent_verified": True,
        "terminal_gate_passed": True,
        "final_defect_count": 0,
        "descent_delta": 1,
    }
    metadata_fields = {item.name: item for item in fields(DialecticalDescentReceipt)}
    assert metadata_fields[name].init is False

    with pytest.raises(TypeError, match="unexpected keyword argument"):
        DialecticalDescentReceipt(**constructor_fields, **{name: stronger_value})

    receipt = DialecticalDescentReceipt(**constructor_fields)
    with pytest.raises(FrozenInstanceError):
        setattr(receipt, name, stronger_value)
    assert receipt.evidence_scope == "SUBMITTED_DEFECT_COUNTS_ONLY"
    assert receipt.semantic_verification == "NOT_PERFORMED"
    assert receipt.authority_effect == "None"
