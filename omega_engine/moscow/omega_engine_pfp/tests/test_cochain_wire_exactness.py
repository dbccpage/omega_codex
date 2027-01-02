"""Exact wire parsing and typed graph errors in the cochain domain.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

import pytest

from omega_engine_pfp.domain.cochain import PromptCellComplex, _parse_bigint, _parse_fraction


@pytest.mark.parametrize("wire", [[7], [[7]], [1, []], [-1, []], [-1, [0]], [1, [0]]])
def test_one_item_lists_and_noncanonical_zero_signs_refuse(wire) -> None:
    with pytest.raises((TypeError, ValueError)):
        _parse_bigint(wire)


@pytest.mark.parametrize("text", ["٣", "+٣", "-٣", "１２"])
def test_non_ascii_digits_refuse(text) -> None:
    with pytest.raises(ValueError):
        _parse_bigint(text)
    with pytest.raises(ValueError):
        _parse_fraction(text)
    with pytest.raises(ValueError):
        _parse_fraction(f"{text}/3")
    with pytest.raises(ValueError):
        _parse_fraction(f"3/{text}")


@pytest.mark.parametrize("wire", [[1, [3]], [[3], 1], [[1], [3]]])
def test_ambiguous_two_item_fraction_lists_refuse(wire) -> None:
    with pytest.raises((TypeError, ValueError)):
        _parse_fraction(wire)


def test_documented_forms_keep_their_value() -> None:
    assert _parse_bigint([1, [3]]) == 3
    assert _parse_bigint([0, []]) == 0
    assert _parse_bigint("12") == 12
    assert _parse_bigint(" -12 ") == -12
    assert _parse_fraction([[1, [0, 1]], [1, [3]]]) == Fraction(4294967296, 3)
    assert _parse_fraction([1, 3]) == Fraction(1, 3)
    assert _parse_fraction("1/3") == Fraction(1, 3)


def test_unknown_graph_vertex_is_a_typed_error() -> None:
    with pytest.raises(ValueError, match="GRAPH_EDGE_VERTEX_UNKNOWN") as failure:
        PromptCellComplex.from_oriented_graph(["a", "b"], [("a", "z")])
    assert not isinstance(failure.value, KeyError)
    with pytest.raises(ValueError, match="GRAPH_EDGE_VERTEX_UNKNOWN"):
        PromptCellComplex.from_oriented_graph(["a", "b"], [("z", "a")])
    assert PromptCellComplex.from_oriented_graph(["a", "b"], [("a", "b")]).e_count == 1
