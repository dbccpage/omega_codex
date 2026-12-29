"""Planar slot custody and the residual interpreter's unary boundary."""

import pytest

from omega_engine.moscow.operads.domain.operad.residual_multicategory import (
    FreeMulticategory,
    MulticategoryTerm,
)
from omega_engine.moscow.operads.infrastructure.residual_multicategory import evaluate_residual_term


def test_substituting_disjoint_slots_in_either_order_preserves_both_children():
    root = MulticategoryTerm("root", ("A", "B"), "R")
    left = MulticategoryTerm("left", ("X",), "A")
    right = MulticategoryTerm("right", ("Y",), "B")

    right_then_left = FreeMulticategory.substitute(
        FreeMulticategory.substitute(root, 1, right), 0, left
    )
    left_then_right = FreeMulticategory.substitute(
        FreeMulticategory.substitute(root, 0, left), 1, right
    )

    assert right_then_left == left_then_right
    assert right_then_left.inputs == ("X", "Y")
    assert right_then_left.children == (left, right)


def test_substitution_into_nested_free_slot_preserves_planar_associativity():
    root = MulticategoryTerm("root", ("A", "B"), "R")
    middle = MulticategoryTerm("middle", ("C", "D"), "B")
    inner = MulticategoryTerm("inner", ("E",), "C")

    nested_after = FreeMulticategory.substitute(
        FreeMulticategory.substitute(root, 1, middle), 1, inner
    )
    nested_before = FreeMulticategory.substitute(
        root, 1, FreeMulticategory.substitute(middle, 0, inner)
    )

    assert nested_after == nested_before
    assert nested_after.inputs == ("A", "E", "D")


def test_substitution_handles_nullary_child_and_rejects_bad_colour():
    root = MulticategoryTerm("root", ("A", "B"), "R")
    constant = MulticategoryTerm("constant", (), "A")
    result = FreeMulticategory.substitute(root, 0, constant)
    assert result.inputs == ("B",)
    assert result.children == (constant,)
    with pytest.raises(TypeError, match="Colour mismatch"):
        FreeMulticategory.substitute(root, 1, constant)


def test_residual_interpreter_refuses_a_multi_input_term():
    term = MulticategoryTerm("root", ("A", "B"), "R")
    with pytest.raises(ValueError, match="requires unary terms"):
        evaluate_residual_term(term, object())
