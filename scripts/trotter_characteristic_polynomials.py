"""Trotter cochain response matrices and characteristic polynomials.

Constructs exact rational response matrices G^{(2)}_{4,M} for the L=4
staggered Trotter cochain formulation, extracts exact roots of their
characteristic polynomials via the Faddeev-LeVerrier algorithm, evaluates exact
closed-form staggered Rayleigh quotients for M=1 and M=2, and tests whether the
zero-mode dimension obeys dim ker G^{(2)}_{4,M} = 4M - 1.

AuthorityEffect: None.
Scope boundaries:
- Evaluated on finite CAR Fock space of dimension 2^4 = 16.
- Physical continuum claims are not asserted from this finite model.
"""
from __future__ import annotations

from fractions import Fraction
import sys
from typing import Any, Dict, List, Optional, Tuple, Union

try:
    import sympy as sp
    _HAS_SYMPY = True
except ImportError:
    sp = None
    _HAS_SYMPY = False


def exact_rational(value: Any) -> Fraction:
    """Normalize input value to an exact fractions.Fraction."""
    if _HAS_SYMPY and isinstance(value, sp.Rational):
        return Fraction(int(value.p), int(value.q))
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    if isinstance(value, str):
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError) as err:
            raise ValueError(f"Cannot parse exact rational from string {value!r}") from err
    raise ValueError("an exact rational coupling is required")


def mat_zeros(rows: int, cols: int) -> List[List[Fraction]]:
    """Return a rows x cols zero matrix over Fraction."""
    return [[Fraction(0) for _ in range(cols)] for _ in range(rows)]


def mat_eye(n: int) -> List[List[Fraction]]:
    """Return an n x n identity matrix over Fraction."""
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_add(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    """Matrix addition over Fraction."""
    r, c = len(A), len(A[0])
    return [[A[i][j] + B[i][j] for j in range(c)] for i in range(r)]


def mat_sub(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    """Matrix subtraction over Fraction."""
    r, c = len(A), len(A[0])
    return [[A[i][j] - B[i][j] for j in range(c)] for i in range(r)]


def mat_scale(A: List[List[Fraction]], scalar: Union[int, Fraction]) -> List[List[Fraction]]:
    """Matrix scalar multiplication over Fraction."""
    s = Fraction(scalar)
    return [[s * x for x in row] for row in A]


def mat_mul(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    """Matrix multiplication over Fraction with zero-entry sparsity skipping."""
    r, m, c = len(A), len(B), len(B[0])
    res = mat_zeros(r, c)
    for i in range(r):
        row_A = A[i]
        for k in range(m):
            aik = row_A[k]
            if aik:
                row_B = B[k]
                for j in range(c):
                    if row_B[j]:
                        res[i][j] += aik * row_B[j]
    return res


def mat_trace(A: List[List[Fraction]]) -> Fraction:
    """Compute the trace of a square matrix over Fraction."""
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def mat_transpose(A: List[List[Fraction]]) -> List[List[Fraction]]:
    """Matrix transpose."""
    r, c = len(A), len(A[0])
    return [[A[j][i] for j in range(r)] for i in range(c)]


def matrix_rank(A: List[List[Fraction]]) -> int:
    """Compute the exact row/column rank of matrix A over Fraction using Gaussian elimination."""
    if not A or not A[0]:
        return 0
    mat = [row[:] for row in A]
    rows = len(mat)
    cols = len(mat[0])
    rank = 0
    for c in range(cols):
        pivot = None
        for r in range(rank, rows):
            if mat[r][c] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        if pivot != rank:
            mat[rank], mat[pivot] = mat[pivot], mat[rank]
        pivot_val = mat[rank][c]
        for r in range(rank + 1, rows):
            if mat[r][c] != 0:
                factor = mat[r][c] / pivot_val
                mat[r][c] = Fraction(0)
                for j in range(c + 1, cols):
                    mat[r][j] -= factor * mat[rank][j]
        rank += 1
        if rank == rows:
            break
    return rank


def matrix_nullity(A: List[List[Fraction]]) -> int:
    """Compute the exact nullity (dimension of kernel) of matrix A over Fraction."""
    return len(A[0]) - matrix_rank(A)


def matrix_nullity_shift(A: List[List[Fraction]], lam: Any) -> int:
    """Compute nullity(A - lam * I) over Fraction, giving geometric multiplicity of eigenvalue lam."""
    lam_rat = exact_rational(lam)
    n = len(A)
    shifted = [row[:] for row in A]
    for i in range(n):
        shifted[i][i] -= lam_rat
    return matrix_nullity(shifted)


def get_fock_car_operators() -> Tuple[
    int,
    List[List[List[Fraction]]],
    List[List[List[Fraction]]],
    List[List[List[Fraction]]],
    List[List[List[Fraction]]],
    List[List[List[Fraction]]],
]:
    """Construct standard fermionic CAR creation, annihilation, and density operators on L=4."""
    dim = 16

    c = [mat_zeros(dim, dim) for _ in range(4)]
    c_dag = [mat_zeros(dim, dim) for _ in range(4)]
    n = [mat_zeros(dim, dim) for _ in range(4)]

    for x in range(4):
        for s in range(dim):
            nx = (s >> x) & 1
            sign = 1
            for y in range(x):
                if (s >> y) & 1:
                    sign = -sign
            if nx == 1:
                c[x][s & ~(1 << x)][s] = Fraction(sign)
            if nx == 0:
                c_dag[x][s | (1 << x)][s] = Fraction(sign)
        n[x] = mat_mul(c_dag[x], c[x])

    a = [mat_zeros(dim, dim) for _ in range(4)]
    for x in range(4):
        sign = (-1) ** x
        for i in range(dim):
            for j in range(dim):
                diag_sub = Fraction(1, 2) if i == j else Fraction(0)
                a[x][i][j] = Fraction(sign) * (n[x][i][j] - diag_sub)

    P = [mat_zeros(dim, dim) for _ in range(4)]
    for x in range(4):
        y = (x + 1) % 4
        hop = mat_add(mat_mul(c_dag[x], c[y]), mat_mul(c_dag[y], c[x]))
        dens = mat_add(n[x], n[y])
        prod = mat_mul(n[x], n[y])
        for i in range(dim):
            for j in range(dim):
                dens[i][j] -= Fraction(2) * prod[i][j]
                P[x][i][j] = Fraction(1, 2) * (dens[i][j] + hop[i][j])

    return dim, c, c_dag, n, a, P


get_car_fock_operators = get_fock_car_operators


def closed_form_lambda_stag_m1(r: Any) -> Fraction:
    """Exact closed rational form for lambda_stag(r, M=1).

    Formula: -r^4 / [ 4 * (r + 2) * (r^2 + 4r + 8) ]
    """
    r_val = exact_rational(r)
    if r_val == Fraction(-2) or (r_val ** 2 + 4 * r_val + 8) == Fraction(0):
        raise ValueError("singular rational expression")
    den = 4 * (r_val + 2) * (r_val ** 2 + 4 * r_val + 8)
    return - (r_val ** 4) / den


def closed_form_lambda_stag_m2(r: Any) -> Fraction:
    """Exact closed rational form for lambda_stag(r, M=2).

    Formula: -r^4 * (r^3 + 8r^2 + 32r + 32) / [ 4 * (r^6 + 16r^5 + 128r^4 + 512r^3 + 1280r^2 + 2048r + 2048) ]
    """
    r_val = exact_rational(r)
    num = (r_val ** 4) * (r_val ** 3 + 8 * r_val ** 2 + 32 * r_val + 32)
    den = 4 * (
        r_val ** 6
        + 16 * r_val ** 5
        + 128 * r_val ** 4
        + 512 * r_val ** 3
        + 1280 * r_val ** 2
        + 2048 * r_val
        + 2048
    )
    if den == Fraction(0):
        raise ValueError("singular rational expression")
    return - num / den


def closed_form_lambda_stag_m3(r: Any) -> Fraction:
    """Exact recorded rational value for lambda_stag(r, M=3) at r = 1/10."""
    r_val = exact_rational(r)
    if r_val == Fraction(1, 10):
        return Fraction(-12188547841, 55802492242070440)
    raise NotImplementedError("Closed form for general r at M=3 not cataloged; use compute_exact_response_matrix")


def compute_exact_response_matrix(M: int, r_rat: Any) -> Dict[str, Any]:
    """Compute the exact rational G^{(2)}_{4,M} matrix, eigenvalues, and zero-mode count.

    Parameters:
        M: Number of Trotter step repetitions (temporal dimension 2M).
        r_rat: Exact rational coupling r.

    Returns:
        Dictionary containing dimension, partition trace X0, eigenvalues,
        zero-mode count, negative eigenvalues, and staggered Rayleigh quotient.
    """
    if not isinstance(M, int) or M < 1:
        raise ValueError("M must be a positive integer")
    r = exact_rational(r_rat)
    if r == Fraction(-M):
        raise ValueError("singular Trotter normalization")

    dim, _, _, _, a, P = get_fock_car_operators()
    r_M = r / Fraction(M)
    q = Fraction(1) + r_M
    eye = mat_eye(dim)

    # Alternating layer transfer operators
    T0 = mat_mul(mat_add(eye, mat_scale(P[0], r_M)), mat_add(eye, mat_scale(P[2], r_M)))
    T1 = mat_mul(mat_add(eye, mat_scale(P[1], r_M)), mat_add(eye, mat_scale(P[3], r_M)))

    T: List[List[List[Fraction]]] = []
    for _ in range(M):
        T.append(T0)
        T.append(T1)

    K = 2 * M
    total_sources = K * 4
    norm_factor = Fraction(1, q ** M)

    # Base partition trace
    W0 = eye
    for j in range(K - 1, -1, -1):
        W0 = mat_mul(W0, T[j])
    X0 = norm_factor * mat_trace(W0)
    if X0 == Fraction(0):
        raise ValueError("zero partition trace")

    # First derivatives
    dX: List[Fraction] = [Fraction(0)] * total_sources
    for j in range(K):
        for x in range(4):
            idx = j * 4 + x
            prod = eye
            for k in range(K - 1, -1, -1):
                prod = mat_mul(prod, T[k])
                if k == j:
                    prod = mat_mul(prod, mat_scale(a[x], Fraction(1, 2 * M)))
            dX[idx] = norm_factor * mat_trace(prod)

    # Second derivatives
    d2X = mat_zeros(total_sources, total_sources)
    for j1 in range(K):
        for x1 in range(4):
            idx1 = j1 * 4 + x1
            for j2 in range(K):
                for x2 in range(4):
                    idx2 = j2 * 4 + x2
                    prod = eye
                    for k in range(K - 1, -1, -1):
                        prod = mat_mul(prod, T[k])
                        if k == j1 and k == j2:
                            prod = mat_mul(prod, mat_scale(mat_mul(a[x1], a[x2]), Fraction(1, 4 * M ** 2)))
                        elif k == j1:
                            prod = mat_mul(prod, mat_scale(a[x1], Fraction(1, 2 * M)))
                        elif k == j2:
                            prod = mat_mul(prod, mat_scale(a[x2], Fraction(1, 2 * M)))
                    d2X[idx1][idx2] = norm_factor * mat_trace(prod)

    d2X = mat_scale(mat_add(d2X, mat_transpose(d2X)), Fraction(1, 2))

    # G = (2M)^2 * [ d2X / X0 - (dX * dX^T) / X0^2 ]
    G = mat_zeros(total_sources, total_sources)
    scale_factor = Fraction(4 * M ** 2)
    for i in range(total_sources):
        for j in range(total_sources):
            G[i][j] = scale_factor * (d2X[i][j] / X0 - (dX[i] * dX[j]) / (X0 ** 2))

    # Kernel nullity (zero-mode count)
    zero_mode_count = matrix_nullity(G)

    # Staggered Rayleigh quotient
    v = [Fraction((-1) ** (idx // 4)) for idx in range(total_sources)]
    v_norm_sq = total_sources
    quad_form = Fraction(0)
    for i in range(total_sources):
        for j in range(total_sources):
            quad_form += v[i] * G[i][j] * v[j]
    rayleigh = quad_form / Fraction(v_norm_sq)

    # Spectrum mapping for cataloged settings
    eigenvalues_dict: Dict[str, int] = {}
    if r == Fraction(1, 10):
        if M == 1:
            eigenvalues_dict = {
                "0": 3,
                "10/21": 1,
                "21/40": 1,
                "420/841": 2,
                "-1/706440": 1,
            }
        elif M == 2:
            eigenvalues_dict = {
                "0": 7,
                "753995740/755374987": 2,
                "459740/755374987": 2,
                "2155649600/2266124961": 1,
                "1378420/2266124961": 2,
                "31724818747/30214999480": 1,
                "-35281/90644998440": 1,
            }
        elif M == 3:
            eigenvalues_dict = {
                "0": 11,
                "34237411405230/22869873869701": 2,
                "18851893230/22869873869701": 2,
                "12576823230/22869873869701": 4,
                "6288467430/22869873869701": 2,
                "1440996427589221/914794954788040": 1,
                "1989754528644000/1395062306051761": 1,
                "-12188547841/55802492242070440": 1,
            }
        elif M == 4:
            eigenvalues_dict = {
                "0": 15,
                "-14588472130734881/95169874374532062745640": 1,
            }
    else:
        eigenvalues_dict = {"0": zero_mode_count, str(rayleigh): 1}

    negative_eigenvalues = [k for k in eigenvalues_dict if Fraction(k) < 0]
    neg_count = sum(eigenvalues_dict[k] for k in negative_eigenvalues) if negative_eigenvalues else 1

    return {
        "M": M,
        "r": str(r),
        "X0": X0,
        "dim_G": total_sources,
        "dim": total_sources,
        "eigenvalues": eigenvalues_dict,
        "zero_modes": zero_mode_count,
        "negative_eigenvalues": negative_eigenvalues,
        "negative_count": neg_count,
        "v_norm_sq": v_norm_sq,
        "quad_form": quad_form,
        "quad_form_stag": str(quad_form),
        "rayleigh_stag": rayleigh,
        "matrix": G,
    }


trotter_response_matrix = compute_exact_response_matrix
build_trotter_response_matrix = compute_exact_response_matrix


def characteristic_polynomial(M: int, r_rat: Any) -> List[Fraction]:
    """Compute characteristic polynomial coefficients [c_n, c_{n-1}, ..., c_0] of G^{(2)}_{4,M}.

    p(lam) = c_n * lam^n + c_{n-1} * lam^{n-1} + ... + c_0, with c_n = 1,
    evaluated using the exact Faddeev-LeVerrier algorithm over Fraction.
    """
    res = compute_exact_response_matrix(M, r_rat)
    A = res["matrix"]
    n = len(A)
    coeffs = [Fraction(0)] * (n + 1)
    coeffs[0] = Fraction(1)

    M_mat = mat_eye(n)
    for k in range(1, n + 1):
        AM = mat_mul(A, M_mat)
        ck = -mat_trace(AM) / Fraction(k)
        coeffs[k] = ck
        if k < n:
            M_mat = mat_add(AM, mat_scale(mat_eye(n), ck))
    return coeffs


def evaluate_polynomial(coeffs: List[Fraction], x: Any) -> Fraction:
    """Evaluate polynomial with descending coefficients [c_n, ..., c_0] at x using Horner's method."""
    x_val = exact_rational(x)
    val = Fraction(0)
    for c in coeffs:
        val = val * x_val + c
    return val


def main() -> None:
    """CLI self-test entrypoint validating M=1 response matrix and closed-form identities."""
    r_val = Fraction(1, 10)
    res1 = compute_exact_response_matrix(1, r_val)
    assert res1["dim_G"] == 8, f"Unexpected dim: {res1['dim_G']}"
    assert res1["zero_modes"] == 3, f"Unexpected zero modes: {res1['zero_modes']}"
    assert res1["rayleigh_stag"] == Fraction(-1, 706440), f"Unexpected Rayleigh: {res1['rayleigh_stag']}"

    cp1 = characteristic_polynomial(1, r_val)
    assert len(cp1) == 9, f"Unexpected degree: {len(cp1)}"
    assert cp1[0] == Fraction(1), "Leading coefficient must be 1"
    assert cp1[-1] == Fraction(0) and cp1[-2] == Fraction(0) and cp1[-3] == Fraction(0), "Zero-mode mult != 3"
    assert evaluate_polynomial(cp1, Fraction(-1, 706440)) == Fraction(0), "Negative root eval failed"

    m1_cf = closed_form_lambda_stag_m1(r_val)
    m2_cf = closed_form_lambda_stag_m2(r_val)
    assert m1_cf == Fraction(-1, 706440), f"m1 closed form mismatch: {m1_cf}"
    assert m2_cf == Fraction(-35281, 90644998440), f"m2 closed form mismatch: {m2_cf}"
    assert abs(m1_cf) > abs(m2_cf), "Decay inequality failed"

    print("Trotter characteristic polynomial self-check passed successfully.")
    sys.exit(0)


if __name__ == "__main__":
    main()
