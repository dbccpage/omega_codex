"""Topological simplex normal form (TSNF) and exact integral homology.

AuthorityEffect: None.

The checks run in the native host action `tsnf_verify`
(`omega_solvers::cert_normal_forms::tsnf`), in checked 128-bit integers. An
overflow or a malformed complex is a refusal (`ValueError`), not a result.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

from ..exact.native import NativeRefusal, invoke

ACTION = "tsnf_verify"


@dataclass(frozen=True)
class TsnfResult:
    """Evaluation result for Topological Simplex Normal Form (TSNF)."""

    is_tsnf: bool
    status: str  # "Accept", "Reject", "Refuse"
    canonical_vertex_order: bool
    stokes_nilpotent: bool
    smith_invariant_divisibility: bool
    euler_poincare_consistent: bool
    betti_numbers: dict[str, int]
    torsion_coefficients: list[int]
    euler_characteristic: int
    defects: tuple[str, ...]


def _call(payload: dict[str, Any]) -> Any:
    try:
        return invoke(ACTION, payload)
    except NativeRefusal as refusal:
        raise ValueError(refusal.message) from refusal


def compute_smith_normal_form(matrix: Sequence[Sequence[int]]) -> list[int]:
    """The nonzero Smith invariants of an integer matrix, each dividing the next."""
    return [int(d) for d in _call({"matrix": [list(row) for row in matrix]})]


def verify_tsnf(
    vertices: Sequence[int],
    edges: Sequence[tuple[int, int]],
    faces: Sequence[tuple[int, int, int]] = (),
    tetrahedra: Sequence[tuple[int, int, int, int]] = (),
) -> TsnfResult:
    """Verify TSNF invariants exactly on a cell complex up to dimension three."""
    wire = _call(
        {
            "vertices": list(vertices),
            "edges": [list(cell) for cell in edges],
            "faces": [list(cell) for cell in faces],
            "tetrahedra": [list(cell) for cell in tetrahedra],
        }
    )
    return TsnfResult(
        is_tsnf=wire["is_tsnf"],
        status=wire["status"],
        canonical_vertex_order=wire["canonical_vertex_order"],
        stokes_nilpotent=wire["stokes_nilpotent"],
        smith_invariant_divisibility=wire["smith_invariant_divisibility"],
        euler_poincare_consistent=wire["euler_poincare_consistent"],
        betti_numbers=dict(wire["betti_numbers"]),
        torsion_coefficients=list(wire["torsion_coefficients"]),
        euler_characteristic=wire["euler_characteristic"],
        defects=tuple(wire["defects"]),
    )
