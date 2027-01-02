"""One prompt profile whose checker is ``verify_cochain_complex``.

Decouples regime complex differential validity (``d1 ∘ d0 = 0``) from
candidate 1-cochain defect syndrome evaluation (Phi1, Gamma2, Trichotomy).
Phi1 is the exact ℓ¹ mass of the quotient distance min_p ||omega - d0 p||_1
certified by exact rational LP dual witness y (d0^T y = 0, ||y||_inf <= w)
with verified zero duality gap.
Active curvature Gamma2 = ||d1 omega||_1 identifies active closure failures
where no 0-cochain prompt rewrite can clear the defect.

AuthorityEffect: None.
Zero-Float Law: Uses exact rational arithmetic (fractions.Fraction).
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Optional, Sequence

PROFILE_NAME = "prompt_cochain_complex_v1"
CHECKER_NAME = "verify_cochain_complex"

_HIGHER_DIFFERENTIAL_UNAVAILABLE = (
    "PO-000 native covering-edge data supplies no C2 or d1"
)
_DIMENSIONS_DO_NOT_COMPOSE = "d1 and d0 dimensions do not compose"
_COMPLEX_CONDITION_FAILED = "d1*d0=0 complex condition failed"
_NON_EXACT_ENTRY = (
    "d1*d0=0 complex condition failed: entry is not an exact integer or rational"
)


class CochainRefusal(Exception):
    """Refusal from the prompt cochain checker. AuthorityEffect: None."""


class HigherDifferentialUnavailable(CochainRefusal):
    """``d1`` was not supplied, matching the Rust refusal of that name."""


class ComplexConditionFailed(CochainRefusal):
    """Shapes do not compose, entries are not exact, or ``d1 ∘ d0 ≠ 0``."""


class TrichotomyStatus(str, Enum):
    """The DER-54 finite obstruction trichotomy status."""
    EXACT = "Exact"
    CLOSED_RESIDUAL = "ClosedResidual"
    ACTIVE_CLOSURE_FAILURE = "ActiveClosureFailure"


@dataclass(frozen=True, slots=True)
class ExactMatrix:
    """Row-major exact matrix. Well-formed means ``rows * cols == len(data)``."""

    rows: int
    cols: int
    data: tuple[Fraction, ...]

    def is_well_formed(self) -> bool:
        return self.rows >= 0 and self.cols >= 0 and self.rows * self.cols == len(self.data)

    def is_zero(self) -> bool:
        return all(entry == 0 for entry in self.data)

    def l1_norm(self) -> Fraction:
        total = Fraction(0, 1)
        for entry in self.data:
            total += abs(entry)
        return total

    def rows_tuple(self) -> tuple[tuple[Fraction, ...], ...]:
        width = self.cols
        return tuple(
            self.data[index * width : (index + 1) * width] for index in range(self.rows)
        )

    def transpose(self) -> ExactMatrix:
        transposed_data: list[Fraction] = []
        for col in range(self.cols):
            for row in range(self.rows):
                transposed_data.append(self.data[row * self.cols + col])
        return ExactMatrix(rows=self.cols, cols=self.rows, data=tuple(transposed_data))

    def get(self, row: int, col: int) -> Fraction:
        if not (0 <= row < self.rows and 0 <= col < self.cols):
            raise IndexError(f"Index out of bounds: ({row}, {col}) for shape ({self.rows}, {self.cols})")
        return self.data[row * self.cols + col]


@dataclass(frozen=True, slots=True)
class CochainSyndromeResultV1:
    """Complete certified 1-cochain evaluation outcome across the DER-54 spectrum."""

    status: TrichotomyStatus
    phi1: Fraction
    gamma2: Fraction
    xi: Fraction
    omega: ExactMatrix
    potential: ExactMatrix
    residual: ExactMatrix
    dual_witness: ExactMatrix
    duality_gap: Fraction
    certificate_verified: bool
    halts_retries: bool

    def to_cochain_residual(self) -> Any:
        """Export as canonical CochainResidualV1 triad."""
        from omega_engine_prompt_civilization.domain.lamarckian import CochainResidualV1
        return CochainResidualV1.from_fractions(
            phi1=self.phi1,
            gamma2=self.gamma2,
            xi=self.xi,
        )


@dataclass(frozen=True, slots=True)
class AdmittedComplexV1:
    """Complex admitted by ``verify_cochain_complex``, with its composition residual."""

    d0: ExactMatrix
    d1: ExactMatrix
    residual: ExactMatrix
    phi1: Fraction

    @property
    def composition_residual(self) -> ExactMatrix:
        return self.residual

    @property
    def c0_dim(self) -> int:
        return self.d0.cols

    @property
    def c1_dim(self) -> int:
        return self.d0.rows

    @property
    def c2_dim(self) -> int:
        return self.d1.rows

    def is_closed(self, omega: object) -> bool:
        """True if d1 * omega == 0."""
        parsed_omega = _parse_vector(omega, self.c1_dim)
        d1_omega = _matmul(self.d1, parsed_omega)
        return d1_omega.is_zero()

    def evaluate_1cochain(
        self,
        omega: object,
        weights: object = None,
    ) -> CochainSyndromeResultV1:
        """Evaluate candidate 1-cochain syndrome across the DER-54 spectrum."""
        parsed_omega = _parse_vector(omega, self.c1_dim)

        # 1. Compute active curvature Gamma2 = ||d1 omega||_1
        d1_omega = _matmul(self.d1, parsed_omega)
        gamma2 = d1_omega.l1_norm()

        # Parse weights if provided
        parsed_weights: Optional[list[Fraction]] = None
        if weights is not None:
            if isinstance(weights, (str, bytes)) or not isinstance(weights, Sequence):
                raise ComplexConditionFailed("Weights must be a sequence of positive exact rationals")
            parsed_weights = [_exact_entry(w) for w in weights]
            if len(parsed_weights) != self.c1_dim:
                raise ComplexConditionFailed(f"Weights length {len(parsed_weights)} does not match C1 dim {self.c1_dim}")
            if any(w <= 0 for w in parsed_weights):
                raise ComplexConditionFailed("All weights must be strictly positive")

        # 2. Solve exact rational LP for Phi1(omega) = min_p ||omega - d0 p||_{1, w}
        potential, residual, dual_witness, phi1, verified = solve_exact_l1_primal_dual(
            self.d0, parsed_omega, parsed_weights
        )

        w_list = parsed_weights if parsed_weights is not None else [Fraction(1, 1)] * self.c1_dim
        primal_val = sum(w_list[i] * abs(residual.data[i]) for i in range(self.c1_dim))
        dual_val = sum(dual_witness.data[i] * parsed_omega.data[i] for i in range(self.c1_dim))
        duality_gap = primal_val - dual_val

        if not verified:
            d0_p = _matmul(self.d0, potential)
            primal_mismatch = sum(
                abs(residual.data[i] - (parsed_omega.data[i] - d0_p.data[i]))
                for i in range(self.c1_dim)
            )
            d0_t_y = _matmul(self.d0.transpose(), dual_witness)
            circulation_mismatch = d0_t_y.l1_norm()
            raise ComplexConditionFailed(
                f"DUAL_CERTIFICATE_VERIFICATION_FAILED: "
                f"duality_gap={duality_gap}, "
                f"primal_residual_mismatch={primal_mismatch}, "
                f"dual_circulation_mismatch={circulation_mismatch}, "
                f"primal_val={primal_val}, dual_val={dual_val}, reported_phi1={phi1}"
            )

        # 3. DER-54 Trichotomy Classification
        if gamma2 > Fraction(0, 1):
            status = TrichotomyStatus.ACTIVE_CLOSURE_FAILURE
            halts_retries = True
        elif phi1 == Fraction(0, 1):
            status = TrichotomyStatus.EXACT
            halts_retries = False
        else:
            status = TrichotomyStatus.CLOSED_RESIDUAL
            halts_retries = False

        return CochainSyndromeResultV1(
            status=status,
            phi1=phi1,
            gamma2=gamma2,
            xi=Fraction(0, 1),
            omega=parsed_omega,
            potential=potential,
            residual=residual,
            dual_witness=dual_witness,
            duality_gap=duality_gap,
            certificate_verified=verified,
            halts_retries=halts_retries,
        )


def _exact_entry(value: object) -> Fraction:
    if type(value) is int:
        return Fraction(value, 1)
    if type(value) is Fraction:
        return Fraction(value.numerator, value.denominator)
    raise ComplexConditionFailed(_NON_EXACT_ENTRY)


def _parse_matrix(value: object) -> ExactMatrix:
    if isinstance(value, (str, bytes)) or not isinstance(value, Sequence):
        raise ComplexConditionFailed(_DIMENSIONS_DO_NOT_COMPOSE)
    rows = list(value)
    if not rows:
        matrix = ExactMatrix(rows=0, cols=0, data=())
    else:
        parsed_rows: list[tuple[Fraction, ...]] = []
        width: int | None = None
        for row in rows:
            if isinstance(row, (str, bytes)) or not isinstance(row, Sequence):
                raise ComplexConditionFailed(_DIMENSIONS_DO_NOT_COMPOSE)
            entries = tuple(_exact_entry(entry) for entry in row)
            if width is None:
                width = len(entries)
            elif len(entries) != width:
                raise ComplexConditionFailed(_DIMENSIONS_DO_NOT_COMPOSE)
            parsed_rows.append(entries)
        matrix = ExactMatrix(
            rows=len(parsed_rows),
            cols=width or 0,
            data=tuple(entry for row in parsed_rows for entry in row),
        )
    if not matrix.is_well_formed():
        raise ComplexConditionFailed(_DIMENSIONS_DO_NOT_COMPOSE)
    return matrix


def _parse_vector(value: object, expected_dim: int) -> ExactMatrix:
    """Parse candidate 1-cochain into an (expected_dim x 1) ExactMatrix."""
    if isinstance(value, ExactMatrix):
        if value.cols == 1 and value.rows == expected_dim:
            return value
        if value.rows == 1 and value.cols == expected_dim:
            return value.transpose()
        raise ComplexConditionFailed(f"ExactMatrix shape ({value.rows}, {value.cols}) != ({expected_dim}, 1)")

    if isinstance(value, (str, bytes)) or not isinstance(value, Sequence):
        raise ComplexConditionFailed("Vector must be a sequence of exact numbers")

    items = list(value)
    if len(items) != expected_dim:
        raise ComplexConditionFailed(f"Vector length {len(items)} != expected dim {expected_dim}")

    entries: list[Fraction] = []
    for item in items:
        if isinstance(item, (list, tuple)):
            if len(item) != 1:
                raise ComplexConditionFailed("Column vector nested rows must each have width 1")
            entries.append(_exact_entry(item[0]))
        else:
            entries.append(_exact_entry(item))

    return ExactMatrix(rows=expected_dim, cols=1, data=tuple(entries))


def _matmul(left: ExactMatrix, right: ExactMatrix) -> ExactMatrix:
    if left.cols != right.rows:
        raise ComplexConditionFailed(_DIMENSIONS_DO_NOT_COMPOSE)
    data: list[Fraction] = []
    for row_index in range(left.rows):
        for col_index in range(right.cols):
            total = Fraction(0, 1)
            for shared in range(left.cols):
                total += left.data[row_index * left.cols + shared] * right.data[
                    shared * right.cols + col_index
                ]
            data.append(total)
    return ExactMatrix(rows=left.rows, cols=right.cols, data=tuple(data))


def verify_phi1_dual_certificate(
    d0: ExactMatrix,
    omega: ExactMatrix,
    weights: Sequence[Fraction],
    alpha: ExactMatrix,
    residual: ExactMatrix,
    dual_witness: ExactMatrix,
    reported_phi1: Fraction,
) -> bool:
    """Replay and certify exact LP duality conditions over Q."""
    m = d0.rows
    # 1. Primal feasibility: r == omega - d0 * alpha
    d0_alpha = _matmul(d0, alpha)
    for i in range(m):
        if residual.data[i] != omega.data[i] - d0_alpha.data[i]:
            return False

    # 2. Dual bound: |y_i| <= w_i
    for i in range(m):
        if abs(dual_witness.data[i]) > weights[i]:
            return False

    # 3. Dual annihilator: d0^T * y == 0
    d0_t = d0.transpose()
    d0_t_y = _matmul(d0_t, dual_witness)
    if not d0_t_y.is_zero():
        return False

    # 4. Zero duality gap: sum w_i |r_i| == sum y_i omega_i == reported_phi1
    primal_val = sum(weights[i] * abs(residual.data[i]) for i in range(m))
    dual_val = sum(dual_witness.data[i] * omega.data[i] for i in range(m))

    return primal_val == reported_phi1 and dual_val == reported_phi1


def solve_exact_l1_primal_dual(
    d0: ExactMatrix,
    omega: ExactMatrix,
    weights: Optional[Sequence[Fraction]] = None,
) -> tuple[ExactMatrix, ExactMatrix, ExactMatrix, Fraction, bool]:
    """Solve min_p ||omega - d0 p||_{1, w} over Q with zero-gap dual certificate y."""
    m, n = d0.rows, d0.cols
    w = list(weights) if weights is not None else [Fraction(1, 1)] * m

    if m == 0:
        p_zero = ExactMatrix(rows=n, cols=1, data=tuple(Fraction(0, 1) for _ in range(n)))
        r_zero = ExactMatrix(rows=0, cols=1, data=())
        y_zero = ExactMatrix(rows=0, cols=1, data=())
        return (p_zero, r_zero, y_zero, Fraction(0, 1), True)

    b_raw = [omega.data[i] for i in range(m)]
    row_signs = [Fraction(1, 1) if b_raw[i] >= 0 else Fraction(-1, 1) for i in range(m)]
    b = [row_signs[i] * b_raw[i] for i in range(m)]

    # Variables: total N = 2n + 2m
    # 0..n-1: gamma^+, n..2n-1: gamma^-, 2n..2n+m-1: r^+, 2n+m..2n+2m-1: r^-
    num_vars = 2 * n + 2 * m

    def get_column(k: int) -> list[Fraction]:
        if k < n:
            return [row_signs[i] * d0.data[i * n + k] for i in range(m)]
        elif k < 2 * n:
            j = k - n
            return [-row_signs[i] * d0.data[i * n + j] for i in range(m)]
        elif k < 2 * n + m:
            i_idx = k - 2 * n
            col = [Fraction(0, 1)] * m
            col[i_idx] = row_signs[i_idx]
            return col
        else:
            i_idx = k - 2 * n - m
            col = [Fraction(0, 1)] * m
            col[i_idx] = -row_signs[i_idx]
            return col

    def get_cost(k: int) -> Fraction:
        if k < 2 * n:
            return Fraction(0, 1)
        elif k < 2 * n + m:
            return w[k - 2 * n]
        else:
            return w[k - 2 * n - m]

    # Initial basis: B = I_m
    basis = [2 * n + i if row_signs[i] == 1 else 2 * n + m + i for i in range(m)]
    b_inv = [[Fraction(1, 1) if r == c else Fraction(0, 1) for c in range(m)] for r in range(m)]
    x_b = [b[i] for i in range(m)]

    max_iterations = 2000 + 20 * (m + n)
    for _ in range(max_iterations):
        # 1. Simplex multipliers: pi^T = c_B^T * B_inv
        c_b = [get_cost(var) for var in basis]
        pi = [Fraction(0, 1)] * m
        for col in range(m):
            for row in range(m):
                pi[col] += c_b[row] * b_inv[row][col]

        # 2. Reduced costs: c_bar_k = c_k - pi^T A_k (Bland's rule: smallest index with negative c_bar)
        entering_var = -1
        for k in range(num_vars):
            col_k = get_column(k)
            pi_dot_a = sum(pi[i] * col_k[i] for i in range(m))
            c_bar = get_cost(k) - pi_dot_a
            if c_bar < Fraction(0, 1):
                entering_var = k
                break

        if entering_var == -1:
            # Optimal
            break

        # 3. Direction d = B_inv * A_entering
        col_ent = get_column(entering_var)
        d = [Fraction(0, 1)] * m
        for r in range(m):
            for c in range(m):
                d[r] += b_inv[r][c] * col_ent[c]

        # 4. Ratio test with Bland's tie-break
        leaving_row = -1
        min_ratio: Optional[Fraction] = None
        for i in range(m):
            if d[i] > Fraction(0, 1):
                ratio = x_b[i] / d[i]
                if min_ratio is None or ratio < min_ratio:
                    min_ratio = ratio
                    leaving_row = i
                elif ratio == min_ratio:
                    if basis[i] < basis[leaving_row]:
                        leaving_row = i

        if leaving_row == -1 or min_ratio is None:
            # Unbounded
            break

        # 5. Pivot update
        pivot_elem = d[leaving_row]
        theta = min_ratio
        new_x_b = [Fraction(0, 1)] * m
        for i in range(m):
            if i == leaving_row:
                new_x_b[i] = theta
            else:
                new_x_b[i] = x_b[i] - d[i] * theta
        x_b = new_x_b

        new_b_inv = [[Fraction(0, 1)] * m for _ in range(m)]
        for c in range(m):
            new_b_inv[leaving_row][c] = b_inv[leaving_row][c] / pivot_elem

        for r in range(m):
            if r != leaving_row:
                factor = d[r]
                for c in range(m):
                    new_b_inv[r][c] = b_inv[r][c] - factor * new_b_inv[leaving_row][c]
        b_inv = new_b_inv
        basis[leaving_row] = entering_var

    # Extract solution
    x_sol = [Fraction(0, 1)] * num_vars
    for row_idx, var in enumerate(basis):
        x_sol[var] = x_b[row_idx]

    p_data = [x_sol[j] - x_sol[n + j] for j in range(n)]
    potential = ExactMatrix(rows=n, cols=1, data=tuple(p_data))

    d0_p = _matmul(d0, potential)
    res_data = [omega.data[i] - d0_p.data[i] for i in range(m)]
    residual = ExactMatrix(rows=m, cols=1, data=tuple(res_data))

    # Recompute exact dual multipliers from optimal basis
    c_b = [get_cost(var) for var in basis]
    pi = [Fraction(0, 1)] * m
    for col in range(m):
        for row in range(m):
            pi[col] += c_b[row] * b_inv[row][col]

    dual_data = [row_signs[i] * pi[i] for i in range(m)]
    dual_witness = ExactMatrix(rows=m, cols=1, data=tuple(dual_data))

    phi1 = sum(w[i] * abs(res_data[i]) for i in range(m))
    verified = verify_phi1_dual_certificate(
        d0=d0,
        omega=omega,
        weights=w,
        alpha=potential,
        residual=residual,
        dual_witness=dual_witness,
        reported_phi1=phi1,
    )

    return (potential, residual, dual_witness, phi1, verified)


def verify_cochain_complex(d0: object, d1: object = None) -> AdmittedComplexV1:
    """Admit ``d1 ∘ d0 = 0`` exactly, or refuse.

    Matches the admitted condition of the Rust ``verify_cochain_complex``:
    missing ``d1`` is refused, non-exact or non-composing matrices are
    refused, and a non-zero composition is refused. The admitted residual
    is that composition; its exact ℓ¹ mass is phi1.
    """
    if d1 is None:
        raise HigherDifferentialUnavailable(_HIGHER_DIFFERENTIAL_UNAVAILABLE)
    parsed_d0 = _parse_matrix(d0)
    parsed_d1 = _parse_matrix(d1)
    if (
        not parsed_d0.is_well_formed()
        or not parsed_d1.is_well_formed()
        or parsed_d1.cols != parsed_d0.rows
    ):
        raise ComplexConditionFailed(_DIMENSIONS_DO_NOT_COMPOSE)
    residual = _matmul(parsed_d1, parsed_d0)
    if not residual.is_zero():
        raise ComplexConditionFailed(_COMPLEX_CONDITION_FAILED)
    return AdmittedComplexV1(
        d0=parsed_d0,
        d1=parsed_d1,
        residual=residual,
        phi1=residual.l1_norm(),
    )


@dataclass(frozen=True, slots=True)
class PromptCochainProfile:
    """The one prompt profile bound to ``verify_cochain_complex``."""

    name: str
    checker_name: str

    def admit(self, d0: object, d1: object = None) -> AdmittedComplexV1:
        """Run this profile's named checker and return its admitted residual."""
        checker = globals()[self.checker_name]
        if checker is not verify_cochain_complex:
            raise ComplexConditionFailed(
                "profile checker is not verify_cochain_complex"
            )
        return checker(d0, d1)


PROMPT_COCHAIN_COMPLEX_PROFILE = PromptCochainProfile(
    name=PROFILE_NAME,
    checker_name=CHECKER_NAME,
)


__all__ = [
    "CHECKER_NAME",
    "PROMPT_COCHAIN_COMPLEX_PROFILE",
    "PROFILE_NAME",
    "AdmittedComplexV1",
    "CochainRefusal",
    "CochainSyndromeResultV1",
    "ComplexConditionFailed",
    "ExactMatrix",
    "HigherDifferentialUnavailable",
    "PromptCochainProfile",
    "TrichotomyStatus",
    "solve_exact_l1_primal_dual",
    "verify_cochain_complex",
    "verify_phi1_dual_certificate",
]
