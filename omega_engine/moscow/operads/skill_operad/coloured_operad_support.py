from __future__ import annotations
import json
from dataclasses import dataclass
from itertools import permutations
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

try:
    from .domain.errors import DomainError
    from omega_engine_operations.domain.rop.result import Err, Ok, Result
except (ImportError, ValueError):
    from omega_engine.moscow.operads.skill_operad.domain.errors import DomainError
    from omega_engine_operations.domain.rop.result import Err, Ok, Result
try:
    from .domain.planar import (
        ArgumentCountError,
        ArityMismatch,
        ColorMismatch,
        ColoredOp,
        OperadError,
        _is_pure_identity,
        formal_compose,
        identity,
        nullary,
        receipt_to_residual,
        Term,
    )
    from .domain.evidence import EMPTY, Residual, Witness
    from .domain.antibodies import AntiMorphism
except (ImportError, ValueError):
    from omega_engine.moscow.operads.skill_operad.domain.planar import (
        ArgumentCountError,
        ArityMismatch,
        ColorMismatch,
        ColoredOp,
        OperadError,
        _is_pure_identity,
        formal_compose,
        identity,
        nullary,
        receipt_to_residual,
        Term,
    )
    from omega_engine.moscow.operads.skill_operad.domain.evidence import EMPTY, Residual, Witness
    from omega_engine.moscow.operads.skill_operad.domain.antibodies import AntiMorphism
Color = str


def make_principal_developer(residual: Residual = EMPTY) -> ColoredOp:
    """1-ary Code → Code skill (illustration)."""

    def body(code: object) -> Tuple[object, Residual]:
        return (code, Residual(obligations=("needs_antibody_check",), risk=0.3))

    return ColoredOp(
        name="principal_developer",
        source_colors=("Code",),
        target_color="Code",
        residual=residual,
        body=body,
    )


def make_type_strengthen() -> ColoredOp:
    """1-ary Code → Code that strengthens types."""

    def body(code: object) -> Tuple[object, Residual]:
        return (code, Residual(obligations=("types_strengthened",), risk=0.1))

    return ColoredOp(
        name="type_strengthen",
        source_colors=("Code",),
        target_color="Code",
        residual=EMPTY,
        body=body,
    )


def make_tester() -> ColoredOp:
    """Code → Evidence."""

    def body(code: object) -> Tuple[object, Residual]:
        return ({"tested": True, "id": id(code)}, Residual(obligations=("tests_passed",), risk=0.0))

    return ColoredOp(
        name="tester", source_colors=("Code",), target_color="Evidence", residual=EMPTY, body=body
    )


def make_apply_contract() -> ColoredOp:
    """2-ary (Code, Contract) → Code."""

    def body(code: object, contract: object) -> Tuple[object, Residual]:
        return (code, Residual(obligations=("contract_applied",), risk=0.2))

    return ColoredOp(
        name="apply_contract",
        source_colors=("Code", "Contract"),
        target_color="Code",
        residual=EMPTY,
        body=body,
    )


def make_binary_merge(out_color: Color = "Code") -> ColoredOp:
    """Simple 2-ary (Code, Code) → out_color."""

    def body(left: object, right: object) -> Tuple[object, Residual]:
        return ((left, right), EMPTY)

    return ColoredOp(
        name="merge",
        source_colors=("Code", "Code"),
        target_color=out_color,
        residual=EMPTY,
        body=body,
    )


def _assert_raises(exc_type: type[Exception], fn: Callable[[], object]) -> bool:
    caught = False
    try:
        fn()
    except exc_type:
        caught = True
    if not caught:
        raise AssertionError(f"Expected {exc_type.__name__} was not raised")
    return True


def _run_tests() -> None:
    f = make_principal_developer()
    _assert_raises(ArityMismatch, lambda: f.compose())
    _assert_raises(ArityMismatch, lambda: f.compose(identity("Code"), identity("Code")))
    _assert_raises(ColorMismatch, lambda: f.compose(identity("Evidence")))
    f_clean = ColoredOp(
        name=f.name,
        source_colors=f.source_colors,
        target_color=f.target_color,
        residual=EMPTY,
        body=f.body,
    )
    g = f_clean.compose(identity("Code"))
    assert g is f_clean, "right unit did not return the same object"
    idc = identity("Code")
    left = idc.compose(f_clean)
    probe = {"code": "x"}
    r1, res1 = f_clean(probe)
    r2, res2 = left(probe)
    assert r1 == r2
    assert res1 == res2

    def body_a(args: Tuple[object, ...]) -> Tuple[object, Residual]:
        return (args[0], Residual(obligations=("from_A",), risk=0.2))

    def body_b(args: Tuple[object, ...]) -> Tuple[object, Residual]:
        return (args[0], Residual(obligations=("from_B",), risk=0.4))

    a = ColoredOp("A", ("Code",), "Code", body_a, EMPTY)
    b = ColoredOp("B", ("Code",), "Code", body_b, EMPTY)
    composed = a.compose(b)
    result, resid = composed("payload")
    assert "from_A" in resid.obligations
    assert "from_B" in resid.obligations
    assert resid.risk == 0.4
    merge = make_binary_merge()
    code_op = nullary("Code", "pure_code", name="const_code")
    other_op = nullary("Code", "other_code", name="const_other")
    bundled = merge.compose(code_op, other_op)
    assert bundled.arity == 0
    val, r = bundled()
    assert val == ("pure_code", "other_code")
    apply = make_apply_contract()
    contract = nullary("Contract", {"inv": "x > 0"})
    pd = make_principal_developer()
    applied = apply.compose(pd, contract)
    assert applied.source_colors == ("Code",)
    assert applied.target_color == "Code"
    t = formal_compose(merge, Term(op=nullary("Code", 1)), Term(op=nullary("Code", 2)))
    val, _ = t.evaluate()
    assert val == (1, 2)
