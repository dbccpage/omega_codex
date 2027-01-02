"""Native valuation, reconstructed witnesses, and honest dual-bound labels."""

from fractions import Fraction

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import locate_host_binary
from omega_engine_operations.use_cases.symbol_game_runner.pr_cochain_audit import audit_sources
from omega_engine_pfp.domain.exact.errors import ExactError
from omega_engine_pfp.domain.homology.cochain import BoundaryMatrix, Cochain
from omega_engine_pfp.infrastructure.adapters.exact_rust_adapter import RustExactEngineAdapter
from omega_engine_pfp.infrastructure.exact_math import ExactRationalSolver
from omega_engine_pfp.infrastructure.reach.receipt import residual_class


@pytest.fixture
def native():
    if locate_host_binary().is_err:
        pytest.skip("native host has not been built")
    return RustExactEngineAdapter()


def test_native_aggregation_keeps_fractional_and_topological_components(native):
    assert native.aggregate_obstructions(
        [[[(0, 1, 1), (1, 2, 1)]]],
        [[[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]],
        1,
        [(Fraction(1, 2), Fraction(1, 3))],
    ) == (Fraction(5, 2), Fraction(13, 3))
    with pytest.raises(ExactError):
        native.aggregate_obstructions([], [], 0, [(Fraction(-1), Fraction(0))])


def test_exact_solver_returns_native_minimum_and_reconstructing_potential(native, monkeypatch):
    solver = ExactRationalSolver()
    monkeypatch.setattr(solver, "_functional", lambda: native)
    boundary = BoundaryMatrix.from_nested_ints([[1], [1]])
    cochain = Cochain.from_ints(1, [1, 3])
    minimum, potential = solver.compute_phi1(boundary, cochain).unwrap()
    assert minimum == Fraction(2)
    repaired = boundary.multiply_vector(potential)
    assert sum(abs(a - b) for a, b in zip(cochain.values, repaired, strict=True)) == minimum
    assert solver.compute_gamma2(
        BoundaryMatrix.from_nested_ints([[1, -1]]), cochain
    ).unwrap() == Fraction(2)


def test_exact_solver_maps_native_unavailability_to_a_refusal(monkeypatch):
    class Missing:
        def evaluate(self, *args):
            raise ExactError("HOST_UNAVAILABLE", "test unavailable host")

    solver = ExactRationalSolver()
    monkeypatch.setattr(solver, "_functional", lambda: Missing())
    assert solver.compute_phi1(
        BoundaryMatrix.from_nested_ints([[1]]), Cochain.from_ints(1, [2])
    ).is_err
    assert solver.compute_gamma2(
        BoundaryMatrix.from_nested_ints([[1]]), Cochain.from_ints(1, [2])
    ).is_err


def test_nonoptimal_dual_witness_is_a_lower_bound():
    # The quotient minimum is 2 here, but this feasible witness attains only 1.
    assert residual_class(
        {"omega": ["2/1"], "d0": [["0/1"]], "d1": [["0/1"]], "alpha": None, "phi": ["1/2"]}
    ) == ("residual_closed", Fraction(1))


def test_real_native_cochain_audit_preserves_structural_residuals(native, tmp_path):
    clean = audit_sources({"example": "x = 1\n"}, "diff", native, tmp_path)
    assert clean["terminal_status"] == "EXACT_REPAIR"
    assert clean["evidence"]["phi1"] == "0"
    broken = audit_sources(
        {"pkg.domain.a": "import pkg.infrastructure.b\n", "pkg.infrastructure.b": "x = 1\n"},
        "diff",
        native,
        tmp_path,
    )
    assert broken["terminal_status"] == "OPEN_RESIDUAL"
    assert broken["evidence"]["defects"]


def test_exact_solver_nilpotency_is_a_native_product(native, monkeypatch):
    solver = ExactRationalSolver()
    monkeypatch.setattr(solver, "_functional", lambda: native)
    # Triangle: three vertices, three edges, one face; d1 @ d0 = 0.
    d0 = BoundaryMatrix.from_nested_ints([[-1, 1, 0], [0, -1, 1], [-1, 0, 1]])
    d1 = BoundaryMatrix.from_nested_ints([[1, 1, -1]])
    assert solver.verify_nilpotency(d0, d1).unwrap() is True
    broken = BoundaryMatrix.from_nested_ints([[1, 1, 1]])
    refusal = solver.verify_nilpotency(d0, broken)
    assert refusal.is_err
    assert "(d1 @ d0)[0, 0] = -2" in str(refusal.unwrap_err())


def test_native_solve_returns_a_potential_or_none(native):
    d0 = [[Fraction(1)], [Fraction(1)]]
    assert native.solve(d0, [Fraction(3), Fraction(3)]) == (Fraction(3),)
    assert native.solve(d0, [Fraction(1), Fraction(2)]) is None
    with pytest.raises(ExactError):
        native.solve([[1.5]], [Fraction(1)])


def test_exact_solver_refuses_without_a_host(monkeypatch):
    class Missing:
        def multiply(self, *args):
            raise ExactError("HOST_UNAVAILABLE", "test unavailable host")

    solver = ExactRationalSolver()
    monkeypatch.setattr(solver, "_functional", lambda: Missing())
    refusal = solver.verify_nilpotency(
        BoundaryMatrix.from_nested_ints([[1]]), BoundaryMatrix.from_nested_ints([[1]])
    )
    assert refusal.is_err
