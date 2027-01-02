"""Mutation bridge: operators, native institution quantities and exact cover, probe agreement.

AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
from fractions import Fraction

import pytest

from omega_engine_cognitive_operations.domain.mutation_bridge import (
    BOOL_NEGATE,
    CMP_FLIP,
    CONST_OFF_BY_ONE,
    RETURN_NONE,
    BridgeRefusal,
    analyse_suite,
    apply_site,
    build_mutants,
    enumerate_sites,
    probe_agreement,
    select_capped,
)
from omega_engine_cognitive_operations.infrastructure.wdp_mutation_suite_adapter import NativeSuiteKernel

KERNEL = NativeSuiteKernel()


def _analyse(ids, cols, prices, n):
    return analyse_suite(ids, cols, prices, n, kernel=KERNEL)


def _cover(cols, prices, n):
    a = _analyse(tuple(f"t{i}" for i in range(len(cols))), cols, prices, n)
    return a.ease_cost, a.ease_witness

SAMPLE = '''
def f(a: int, ok: bool = True) -> bool:
    """Doc 7."""
    if a > 3 and not ok:
        return False
    return a == 4
'''


def test_sites_are_listed_in_source_order_with_declared_operators() -> None:
    sites = enumerate_sites(SAMPLE)
    keys = [(s.line, s.col) for s in sites]
    assert keys == sorted(keys)
    ops = [(s.operator, s.detail) for s in sites]
    assert (CMP_FLIP, "Gt->LtE") in ops
    assert (CMP_FLIP, "Eq->NotEq") in ops
    assert (CONST_OFF_BY_ONE, "3->4") in ops
    assert (CONST_OFF_BY_ONE, "4->5") in ops
    assert (BOOL_NEGATE, "And->Or") in ops
    assert (BOOL_NEGATE, "drop-not") in ops
    assert (BOOL_NEGATE, "False->True") in ops
    assert sum(1 for o, _ in ops if o == RETURN_NONE) == 2
    assert (BOOL_NEGATE, "True->False") in ops  # a default value is code, not annotation


def test_annotations_and_decorators_are_not_mutated() -> None:
    source = "@deco(1)\ndef g(a: Annotated[int, 5]) -> Annotated[int, 6]:\n    return a\n"
    details = [s.detail for s in enumerate_sites(source)]
    assert details == ["return-value->None"]


def test_enumeration_is_deterministic() -> None:
    assert enumerate_sites(SAMPLE) == enumerate_sites(SAMPLE)


def test_apply_site_edits_exactly_one_place() -> None:
    by_detail = {s.detail: s for s in enumerate_sites(SAMPLE)}
    assert "a > 3" not in apply_site(SAMPLE, by_detail["Gt->LtE"])
    assert "a <= 3" in apply_site(SAMPLE, by_detail["Gt->LtE"])
    assert "a > 4" in apply_site(SAMPLE, by_detail["3->4"])
    assert "a > 3 or not ok" in apply_site(SAMPLE, by_detail["And->Or"])
    dropped = apply_site(SAMPLE, by_detail["drop-not"])
    assert "a > 3 and ok" in dropped
    assert "return None" in apply_site(SAMPLE, by_detail["return-value->None"])


def test_apply_site_refuses_a_mismatched_site() -> None:
    site = enumerate_sites(SAMPLE)[0]
    bad = type(site)(CMP_FLIP, site.line, site.col, 0, 0, "x")
    with pytest.raises(BridgeRefusal) as err:
        apply_site(SAMPLE, bad)
    assert err.value.code == "SITE_MISMATCH"
    far = type(site)(CMP_FLIP, 1, 1, 10_000, 0, "x")
    with pytest.raises(BridgeRefusal) as err2:
        apply_site(SAMPLE, far)
    assert err2.value.code == "SITE_OUT_OF_RANGE"


def test_select_capped_spreads_indices_and_refuses_bad_cap() -> None:
    assert select_capped(5, 12) == (0, 1, 2, 3, 4)
    assert select_capped(24, 12) == tuple(range(0, 24, 2))
    assert select_capped(20, 3) == (0, 6, 13)
    with pytest.raises(BridgeRefusal):
        select_capped(5, 0)
    with pytest.raises(BridgeRefusal):
        select_capped(5, 21)


def test_build_mutants_caps_and_numbers_from_one() -> None:
    mutants, n_sites, dropped = build_mutants(SAMPLE, 4)
    assert n_sites == len(enumerate_sites(SAMPLE))
    assert [m.index for m in mutants] == list(range(1, len(mutants) + 1))
    assert len(mutants) + dropped == 4
    assert all(m.source != SAMPLE for m in mutants)
    assert build_mutants(SAMPLE, 4) == (mutants, n_sites, dropped)


# columns are tests, rows are points: point 0 is P0, 1..3 are mutants
HAND = ((0, 1, 1, 0), (0, 1, 0, 0), (0, 0, 0, 0))


def test_hand_computed_suite() -> None:
    a = _analyse(("t0", "t1", "t2"), HAND, (1, 1, 1), 4)
    assert a.class_count == 3
    assert a.killed == (1, 2) and a.surviving == (3,)
    assert a.redundancy_by_mutant == (2, 1, 0)
    assert a.ease_cost == 1 and a.ease_witness == (0,)
    assert a.constant_members == (2,)
    assert a.removal_neutral_members == (2,)
    assert a.class_count_without == (2, 2, 3)
    assert a.mutation_score() == Fraction(2, 3)
    assert a.ease_ratio() == Fraction(1, 3)


def test_class_count_and_redundancy_basics() -> None:
    assert _analyse((), (), (), 4).class_count == 1
    a = _analyse(("t0", "t1", "t2"), HAND, (1, 1, 1), 4)
    assert a.class_count == 3
    assert a.redundancy_by_mutant[0] == 2 and a.redundancy_by_mutant[2] == 0


def test_min_cover_matches_brute_force_on_every_small_suite() -> None:
    prices = (1, 2, 3)
    column_options = [(0, *bits) for bits in itertools.product((0, 1), repeat=3)]
    for cols in itertools.product(column_options, repeat=3):
        killed = [m for m in (1, 2, 3) if any(c[m] for c in cols)]
        best = None
        for r in range(len(cols) + 1):
            for subset in itertools.combinations(range(3), r):
                if all(any(cols[i][m] for i in subset) for m in killed):
                    cost = sum(prices[i] for i in subset)
                    best = cost if best is None else min(best, cost)
        cost, witness = _cover(cols, prices, 4)
        assert cost == best
        assert sum(prices[i] for i in witness) == cost
        assert all(any(cols[i][m] for i in witness) for m in killed)


def test_min_cover_uses_declared_prices() -> None:
    cols = ((0, 1, 1), (0, 1, 0), (0, 0, 1))
    assert _cover(cols, (10, 1, 1), 3) == (2, (1, 2))
    assert _cover(cols, (1, 1, 1), 3) == (1, (0,))


def test_analyse_refuses_out_of_contract_input() -> None:
    with pytest.raises(BridgeRefusal) as e1:
        _analyse(("a",), ((1, 0),), (1,), 2)
    assert e1.value.code == "BASELINE_FAILS"
    with pytest.raises(BridgeRefusal) as e2:
        _analyse(("a",), ((0, 2),), (1,), 2)
    assert e2.value.code == "COLUMN_VALUE"
    with pytest.raises(BridgeRefusal) as e3:
        _analyse(("a",), ((0, 1, 1),), (1,), 2)
    assert e3.value.code == "COLUMN_LENGTH"
    with pytest.raises(BridgeRefusal) as e4:
        _analyse(("a", "b"), ((0, 1),), (1,), 2)
    assert e4.value.code == "COLUMN_ARITY"
    with pytest.raises(BridgeRefusal) as e5:
        _cover(((0, 1),), (0,), 2)
    assert e5.value.code == "PRICE_NONPOSITIVE"
    with pytest.raises(BridgeRefusal) as e6:
        _analyse(("a",), ((0, 1),), (1, 1), 2)
    assert e6.value.code == "PRICE_ARITY"


def test_empty_suite_and_no_kill() -> None:
    assert _cover((), (), 3) == (0, ())
    a = _analyse(("t",), ((0, 0, 0),), (1,), 3)
    assert a.killed == () and a.ease_cost == 0
    assert a.removal_neutral_members == (0,)


TEST_SOURCE = '''
def test_real():
    assert f(1) == 2

def test_trivial():
    assert True

def test_raises_only():
    with pytest.raises(ValueError):
        f(-1)

class TestK:
    def test_dup(self):
        assert f(1) == 2
'''


def test_probe_agreement_reports_each_kind_of_disagreement() -> None:
    ids = ("m.py::test_real", "m.py::test_trivial", "m.py::test_raises_only", "m.py::TestK::test_dup[x]")
    # real and dup have the same column (dup is removal-neutral); trivial is constant;
    # raises_only has no assert but separates a mutant.
    cols = ((0, 1, 0), (0, 0, 0), (0, 0, 1), (0, 1, 0))
    a = _analyse(ids, cols, (1, 1, 1, 1), 3)
    report = probe_agreement(a, TEST_SOURCE)
    kinds = {d["test"]: d["kind"] for d in report["disagreements"]}  # type: ignore[index]
    assert kinds == {
        "m.py::test_raises_only": "probe_flag_but_separates",
        "m.py::TestK::test_dup[x]": "duplicate_separation_but_probe_silent",
        "m.py::test_real": "duplicate_separation_but_probe_silent",
    }
    assert report["agree"] is False
    assert report["probe_flagged"] == 2
    assert report["removal_neutral"] == 3


def test_probe_agreement_agrees_on_constant_trivial_test() -> None:
    a = _analyse(("m.py::test_real", "m.py::test_trivial"), ((0, 1), (0, 0)), (1, 1), 2)
    report = probe_agreement(a, TEST_SOURCE)
    assert report["agree"] is True
    assert report["disagreements"] == []


def test_a_reply_for_another_carrier_or_without_authority_is_refused() -> None:
    class Lying:
        def __init__(self, patch):
            self.patch = patch

        def analyse(self, request):
            reply = dict(KERNEL.analyse(request))
            reply.update(self.patch)
            return reply

    for patch in ({"n_points": 9}, {"authority_effect": "Authorize"}, {"killed": [1.0]},
                  {"mutation_score": 0.5}):
        with pytest.raises(BridgeRefusal) as err:
            analyse_suite(("t",), ((0, 1),), (1,), 2, kernel=Lying(patch))
        assert err.value.code == "NATIVE_REPLY_INVALID"


def test_an_unavailable_host_fails_closed_without_a_python_fallback(tmp_path) -> None:
    from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost

    missing = NativeSuiteKernel(RustSymbolGameHost(tmp_path / "no_such_host"))
    with pytest.raises(BridgeRefusal) as err:
        analyse_suite(("t",), ((0, 1),), (1,), 2, kernel=missing)
    assert err.value.code == "VERIFIER_ADAPTER_UNAVAILABLE"
