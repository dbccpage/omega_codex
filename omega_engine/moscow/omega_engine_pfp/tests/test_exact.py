"""Exact rationals: differential tests against fractions.Fraction on a seeded
corpus, golden vectors for the text form, and refusals by exact code.

Migrated into omega_engine_pfp/tests/test_exact.py under Clean Architecture.
AuthorityEffect: None.
"""

from __future__ import annotations

import random
from collections.abc import Callable
from fractions import Fraction

import pytest

from omega_engine_pfp.domain.exact import ExactError, Q, fmt_q, parse_q
from omega_engine_pfp.domain.exceptions import DomainError

SEED = 20260924


def _corpus(n: int) -> list[tuple[int, int]]:
    rng = random.Random(SEED)
    out = []
    for _ in range(n):
        d = rng.randint(1, 60)
        out.append((rng.randint(-90, 90), d))
    return out


def _f(x: Q) -> Fraction:
    return Fraction(x.num, x.den)


def test_differential_against_fraction() -> None:
    xs = _corpus(120)
    for (a, b), (c, d) in zip(xs, xs[1:]):
        p, q = Q.of(a, b), Q.of(c, d)
        fp, fq = Fraction(a, b), Fraction(c, d)
        assert _f(p) == fp and _f(q) == fq
        assert _f(p + q) == fp + fq
        assert _f(p - q) == fp - fq
        assert _f(p * q) == fp * fq
        if c != 0:
            assert _f(p / q) == fp / fq
        assert (p < q) == (fp < fq) and (p <= q) == (fp <= fq)
        assert (p > q) == (fp > fq) and (p >= q) == (fp >= fq)
        assert (p == q) == (fp == fq)
        assert fmt_q(p) == f"{fp.numerator}/{fp.denominator}"


def test_golden_text_vectors() -> None:
    assert fmt_q(Q(5)) == "5/1"
    assert fmt_q(Q(0)) == "0/1"
    assert fmt_q(Q.of(-6, 4)) == "-3/2"
    assert parse_q("-3/2") == Q(-3, 2)
    assert str(Q(1, 3)) == "1/3" and repr(Q(1, 3)) == "Q(1, 3)"


@pytest.mark.parametrize(
    ("text", "code"),
    [
        ("5", "RR-PARSE"),
        ("0.5", "RR-PARSE"),
        ("1e3", "RR-PARSE"),
        ("+1/2", "RR-PARSE"),
        ("-0/1", "RR-PARSE"),
        ("1/0", "RR-PARSE"),
        ("2/4", "RR-NOT-REDUCED"),
    ],
)
def test_parse_refusals(text: str, code: str) -> None:
    with pytest.raises(ExactError) as e:
        parse_q(text)
    assert e.value.code == code
    assert isinstance(e.value, DomainError)


def test_float_refused_everywhere() -> None:
    floats: list[Callable[[], object]] = [
        lambda: Q(0.5, 1),  # type: ignore[arg-type]
        lambda: Q(1, 2.0),  # type: ignore[arg-type]
        lambda: parse_q(0.5),
    ]
    for bad in floats:
        with pytest.raises(ExactError) as e:
            bad()
        assert e.value.code == "RR-FLOAT"
    with pytest.raises(ExactError) as e:
        fmt_q(0.5)  # type: ignore[arg-type]
    assert e.value.code == "RR-FLOAT"


def test_other_refusals() -> None:
    cases: list[tuple[Callable[[], object], str]] = [
        (lambda: Q(True, 1), "RR-NOT-INTEGER"),
        (lambda: Q(1, 0), "RR-DENOMINATOR"),
        (lambda: Q(2, 4), "RR-NOT-REDUCED"),
        (lambda: Q.of(1, 0), "RR-DENOMINATOR"),
        (lambda: Q(0).inv(), "RR-DIVISION-BY-ZERO"),
        (lambda: parse_q(3), "RR-PARSE"),
        (lambda: fmt_q("x"), "RR-PARSE"),  # type: ignore[arg-type]
    ]
    for fn, code in cases:
        with pytest.raises(ExactError) as e:
            fn()
        assert e.value.code == code
        assert isinstance(e.value, DomainError)
    with pytest.raises(AttributeError):
        Q(1).num = 2


def test_exact_type_equality_invariants() -> None:
    """Verify Value Object Exact-Type Equality Invariant."""
    q = Q(1, 2)

    assert (q == "1/2") is False
    assert (q == 0.5) is False
    assert (q == Fraction(1, 2)) is False


def test_exact_rust_adapter_protocol_compliance() -> None:
    """Verify RustExactEngineAdapter implements Domain Protocols and delegates correctly."""
    from omega_engine_pfp.domain.ports import ExactLinearAlgebraPort
    from omega_engine_pfp.infrastructure.adapters.exact_rust_adapter import (
        RustExactEngineAdapter,
    )

    adapter = RustExactEngineAdapter(host=None)
    assert isinstance(adapter, ExactLinearAlgebraPort)

    # Test linear algebra port delegation
    mat = [[Q(1), Q(0)], [Q(0), Q(2)]]
    assert adapter.determinant(mat) == Q(2)
    assert adapter.rank(mat) == 2
    assert adapter.is_positive_definite(mat) is True
