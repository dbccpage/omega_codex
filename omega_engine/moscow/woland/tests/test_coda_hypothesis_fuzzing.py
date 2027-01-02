"""Property-based adversarial Hypothesis fuzzing for CodaEvaluationAdapter.

Python does not compute or certify Phi1. The Phi1 properties below therefore
run only against a built native host (``omega_symbol_game`` for the L1
certificate, ``omega_coda_cli`` for the shift property) and are skipped, by
name, when it is absent:
1. Exact coboundary vanishing: Phi_1(d0 * f) == 0.
2. Uniform cycle scaling: Phi_1(c * 1) == |c| * n with a verified dual witness.
3. Full coboundary shift invariance in native Simplex LP: Phi_1(c * 1 + d0 * f) == |c| * n.
4. Subadditivity (triangle inequality): Phi_1(x1 + x2) <= Phi_1(x1) + Phi_1(x2).
5. Zero-Float Law: recursive assertion of zero float types across all evaluation outputs.

Without any host, the retired ``force_python`` path is fuzzed instead: every
input yields the typed residual refusal, never a number.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

try:
    from hypothesis import given, settings
    from hypothesis import strategies as st
except ModuleNotFoundError:
    from omega_engine_pfp.tests._hypothesis_compat import (
        given,
        settings,
        strategies as st,
    )


from omega_engine_pfp.ffi import find_omega_symbol_game_binary
from omega_engine_woland.domain.coda_refusal import (
    PYTHON_PHI1_PATH_RETIRED,
    SWARM_ORCHESTRATION_UNAVAILABLE,
    CodaResidualRefusal,
)
from omega_engine_woland.domain.swarm_models import CodaEvaluationResult
from omega_engine_woland.infrastructure.coda_adapter import CodaEvaluationAdapter


def _symbol_game_host_built() -> bool:
    try:
        find_omega_symbol_game_binary()
    except FileNotFoundError:
        return False
    return True


requires_l1_host = pytest.mark.skipif(
    not _symbol_game_host_built(),
    reason="omega_symbol_game host is not built; Phi1 is never computed in Python",
)


def _build_n_cycle_d0(n: int) -> list[list[Fraction]]:
    """Builds the d0 coboundary matrix for an n-cycle simplicial 1-complex."""
    d0: list[list[Fraction]] = []
    for i in range(n):
        row = [Fraction(0, 1)] * n
        row[i] = Fraction(-1, 1)
        row[(i + 1) % n] = Fraction(1, 1)
        d0.append(row)
    return d0


def _apply_d0(d0: list[list[Fraction]], f: list[Fraction]) -> list[Fraction]:
    """Computes x = d0 * f."""
    n = len(d0)
    width = len(d0[0])
    assert len(f) == width
    return [sum(d0[i][j] * f[j] for j in range(width)) for i in range(n)]


def _walk_no_floats(obj: Any) -> None:
    """Verifies that an object and all nested structures contain zero float values."""
    if isinstance(obj, float):
        raise TypeError(f"Zero-Float Law violation: found float value {obj}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _walk_no_floats(k)
            _walk_no_floats(v)
    elif isinstance(obj, (list, tuple, set)):
        for item in obj:
            _walk_no_floats(item)
    elif hasattr(obj, "__dict__"):
        for v in vars(obj).values():
            _walk_no_floats(v)


def _get_native_binary_path() -> Path | None:
    """Locates the compiled omega_coda_cli binary if available."""
    candidates = [
        Path(__file__).resolve().parents[2] / "crates_rs" / "target" / "debug" / "omega_coda_cli.exe",
        Path(__file__).resolve().parents[2] / "crates_rs" / "target" / "debug" / "omega_coda_cli",
        Path(__file__).resolve().parents[3] / "omega_engine" / "crates_rs" / "target" / "debug" / "omega_coda_cli.exe",
        Path(__file__).resolve().parents[3] / "omega_engine" / "crates_rs" / "target" / "debug" / "omega_coda_cli",
    ]
    for c in candidates:
        if c.is_file():
            return c
    return None


@requires_l1_host
@settings(max_examples=5, deadline=None)
@given(
    n=st.integers(min_value=3, max_value=12),
    f_vals=st.lists(st.integers(min_value=-10, max_value=10), min_size=3, max_size=12),
)
def test_hypothesis_exact_coboundary_vanishes(
    n: int,
    f_vals: list[int],
) -> None:
    """Property: Any exact coboundary x = d0 * f has Phi_1 == 0 and grade ExactRepair."""
    adapter = CodaEvaluationAdapter()
    d0 = _build_n_cycle_d0(n)
    f = [Fraction(v, 1) for v in (f_vals[:n] + [0] * max(0, n - len(f_vals)))[:n]]
    x = _apply_d0(d0, f)

    res = adapter.evaluate(
        task_id=f"fuzz_exact_coboundary_{n}",
        x_vector=x,
        coboundary_d0=d0,
    )
    assert isinstance(res, CodaEvaluationResult), res

    assert res.phi1 == Fraction(0, 1)
    assert res.gamma2 == Fraction(0, 1)
    assert res.grade == "ExactRepair"
    assert res.dual_witness_certificate is not None
    assert res.dual_witness_certificate.is_valid()
    assert res.terminal_kind == "ClosedResidual"
    _walk_no_floats(res)


@requires_l1_host
@settings(max_examples=5, deadline=None)
@given(
    n=st.integers(min_value=3, max_value=12),
    c_num=st.integers(min_value=-10, max_value=10).filter(lambda x: x != 0),
)
def test_hypothesis_uniform_cycle_norm(
    n: int,
    c_num: int,
) -> None:
    """Property: A uniform 1-cycle x = c * 1 has Phi_1 == |c| * n and a valid dual witness."""
    adapter = CodaEvaluationAdapter()
    d0 = _build_n_cycle_d0(n)
    c = Fraction(c_num, 1)
    x = [c] * n

    res = adapter.evaluate(
        task_id=f"fuzz_uniform_cycle_{n}_{c_num}",
        x_vector=x,
        coboundary_d0=d0,
    )
    assert isinstance(res, CodaEvaluationResult), res

    expected_phi1 = abs(c) * n
    assert res.phi1 == expected_phi1
    assert res.gamma2 == Fraction(0, 1)
    assert res.grade == "CoherentResidual"
    assert res.dual_witness_certificate is not None
    assert res.dual_witness_certificate.is_valid()
    assert res.dual_witness_pairing == expected_phi1
    assert len(res.dual_witness_vector) == n
    _walk_no_floats(res)


@settings(max_examples=5, deadline=None)
@given(
    n=st.integers(min_value=3, max_value=8),
    c_num=st.integers(min_value=-6, max_value=6).filter(lambda x: x != 0),
    f_vals=st.lists(st.integers(min_value=-4, max_value=4), min_size=3, max_size=8),
)
def test_hypothesis_native_coboundary_shift_invariance(
    n: int,
    c_num: int,
    f_vals: list[int],
) -> None:
    """Property: In native Simplex LP, Phi_1 is strictly invariant under coboundary shifts:

    Phi_1(c * 1 + d0 * f) == |c| * n.
    """
    bin_path = _get_native_binary_path()
    if bin_path is None:
        return

    orig_env = os.environ.get("OMEGA_CODA_BIN")
    try:
        os.environ["OMEGA_CODA_BIN"] = str(bin_path)
        adapter = CodaEvaluationAdapter()
        d0 = _build_n_cycle_d0(n)
        c = Fraction(c_num, 1)
        f = [Fraction(v, 1) for v in (f_vals[:n] + [0] * max(0, n - len(f_vals)))[:n]]
        df = _apply_d0(d0, f)
        x = [c + df[i] for i in range(n)]

        res = adapter.evaluate(
            task_id=f"fuzz_native_shift_{n}_{c_num}",
            x_vector=x,
            coboundary_d0=d0,
            force_python=False,
        )

        assert isinstance(res, CodaEvaluationResult), res
        expected_phi1 = abs(c) * n
        assert res.phi1 == expected_phi1
        assert res.grade == "CoherentResidual"
        assert res.dual_witness_certificate is not None
        assert res.dual_witness_certificate.is_valid()
        assert res.dual_witness_pairing == expected_phi1
        _walk_no_floats(res)
    finally:
        if orig_env is None:
            os.environ.pop("OMEGA_CODA_BIN", None)
        else:
            os.environ["OMEGA_CODA_BIN"] = orig_env


@requires_l1_host
@settings(max_examples=5, deadline=None)
@given(
    n=st.integers(min_value=3, max_value=8),
    c1=st.integers(min_value=-5, max_value=5),
    c2=st.integers(min_value=-5, max_value=5),
)
def test_hypothesis_subadditivity_triangle_inequality(
    n: int,
    c1: int,
    c2: int,
) -> None:
    """Property: Phi_1 satisfies the triangle inequality Phi_1(x1 + x2) <= Phi_1(x1) + Phi_1(x2)."""
    adapter = CodaEvaluationAdapter()
    d0 = _build_n_cycle_d0(n)
    x1 = [Fraction(c1, 1)] * n
    x2 = [Fraction(c2, 1)] * n
    x12 = [Fraction(c1 + c2, 1)] * n

    res1 = adapter.evaluate(task_id="tri_1", x_vector=x1, coboundary_d0=d0)
    res2 = adapter.evaluate(task_id="tri_2", x_vector=x2, coboundary_d0=d0)
    res12 = adapter.evaluate(task_id="tri_12", x_vector=x12, coboundary_d0=d0)

    assert isinstance(res1, CodaEvaluationResult), res1
    assert isinstance(res2, CodaEvaluationResult), res2
    assert isinstance(res12, CodaEvaluationResult), res12
    assert res12.phi1 <= res1.phi1 + res2.phi1
    _walk_no_floats(res12)


@settings(max_examples=5, deadline=None)
@given(
    n=st.integers(min_value=3, max_value=12),
    vals=st.lists(st.integers(min_value=-10, max_value=10), min_size=3, max_size=12),
)
def test_hypothesis_force_python_always_refuses(n: int, vals: list[int]) -> None:
    """Property: the retired Python path refuses every input and returns no number."""
    adapter = CodaEvaluationAdapter()
    d0 = _build_n_cycle_d0(n)
    x = [Fraction(v, 1) for v in (vals[:n] + [0] * max(0, n - len(vals)))[:n]]

    res = adapter.evaluate(
        task_id=f"fuzz_force_python_{n}",
        x_vector=x,
        coboundary_d0=d0,
        force_python=True,
    )

    assert isinstance(res, CodaResidualRefusal)
    assert res.code == SWARM_ORCHESTRATION_UNAVAILABLE
    assert res.reason_code == PYTHON_PHI1_PATH_RETIRED
    assert res.source_file.endswith("coda_adapter.py")
    assert not hasattr(res, "phi1")
    _walk_no_floats(res)
