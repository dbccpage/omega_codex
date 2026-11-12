#!/usr/bin/env python3
"""Exact fermion sign fixtures: the free two-fermion triangle, Hubbard-Stratonovich
determinant weights (two negative witnesses, a pairing census, a two-route replay), the
meron cluster reconstruction of a U = t chain, and the Sylvester inertia of the
Appendix W CAR response for M = 1, 2, 3, 4. Every figure is FINITE_COMPUTATION over
exact integers and fractions.Fraction; floats and bools are refused as data.

Sources (read-only references, reconstructed from the stated claims; no legacy data is
loaded and no legacy code is imported; the stated legacy numbers are literals in
LEGACY below):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795:
  code/python/src/fsp/fermionic_hamiltonian.py (`DiscreteFermionicHamiltonian`,
  `free_triangle_analytics`); dag/derivations/26_fsp/tfq_1191_fsp_free_triangle_representation.md;
  code/python/src/fsp/sign_sql/exact_models.py (`meron_database`, `meron_summary`,
  `meron_transfer_trace`, `kinetic_matrix`, `auxiliary_hubbard`, `hubbard_transfer_trace`)
  with code/python/src/fsp/databases/meron_hubbard.sql and
  code/python/tests/fsp/sign_sql/test_exact_models.py (the stated values 912, 1296, 19/27,
  192, 36864); code/python/src/fsp/hubbard_scaling.py (`exact_kinetic_matrix`);
  dag/derivations/independent/fsp-hubbard-protected-representations.md (section 3, the
  two stated witness determinant pairs); code/rust/src/wdp/derivation_controls/
  wdp_appw_all_m_inertia.rs (response construction, Sylvester routine, the four rows).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/tests/core_wdp/derivation_controls/wdp_appw_all_m_inertia.rs (the same
  computation, refactored; same four rows).

Reused Omega code: `hop_amplitude` of scripts/check_exchange_sign_index.py (two-occupant
hop amplitudes, ordered-occupancy convention) builds the triangle Hamiltonian, and
`get_fock_car_operators` of scripts/trotter_characteristic_polynomials.py supplies the
L = 4 CAR staggered observables and bond operators. The scaled M = 1 response table of
lean4/WitnessedDifference/CARResponseWitness.lean and the scaled Euler transfer matrix
of lean4/WitnessedDifference/FermionSignFixtures.lean are read as text and compared
entry by entry with the matrices built here.

Part A, free triangle (TFQM fermion_lie-0/free-triangle-two-fermion-spectrum and
fermion_lie-1/free-triangle-path-census). Two spinless fermions on K3, t = 1, U = 0, basis
{0,1}, {0,2}, {1,2}. Checked: H is the integer matrix built from `hop_amplitude`, trace 0,
(H + I)(H - 2I) = 0 and H is not scalar, so its spectrum is {-1, -1, 2}; the one-body
matrix -A(K3) has (-A + 2I)(-A - I) = 0 and trace 0, spectrum {-2, 1, 1}; the
pair sums are -1, -1, 2. The three-cycle product of the off-diagonal entries of -H is
negative, and no +1/-1 diagonal basis change makes every off-diagonal entry of H
nonpositive (all 8 checked), while -A(K3) already has nonpositive off-diagonal entries.
The Euler transfer T = I - (2/3)H (beta = 2, three slices) has 27 closed paths with
weights 1 (3 paths), 4/9 (18) and -8/27 (6), summing to tr T^3 = 249/27; this equals
2 (5/3)^3 + (-1/3)^3 from the eigenvalues 5/3, 5/3, -1/3 of T. Restated: the legacy
"the single-particle basis has none [no alternating signs]" holds for exp(-beta H)
(Z = 2 e^2 + e^-4, not computed here: it needs exp) but not for the Euler sum, whose
eigenbasis form carries the negative term (-1/3)^3 = -1/27, because 1 - (2/3) 2 < 0.

Part B, Hubbard-Stratonovich determinants (TFQM fermion_lie-1/hubbard-negative-weight-
witnesses, fermion_lie-0/hubbard-hs-determinant-replay). Kinetic matrix: the palindromic
product of bond matrices [[c, s], [s, c]], c = (r + 1/r)/2, s = (r - 1/r)/2, over the
sorted bond list then reversed (the order of `kinetic_matrix`; the derivation note states
the witness numbers depend on it). Slice matrix K V_sigma(t), V = diag(z h^(+-s)), field
bit t*sites + j; d_sigma = det(I + B_sigma). Checked: (1) on the 4-site ring, M = 4,
r = 2, h = 8, z = 2, mask 15721: d_up > 0 > d_down, both equal to the stated fractions;
(2) on the triangle, M = 4, r = 2, h = 8, z = 1, mask 1281: the same; each determinant is
recomputed by Leibniz expansion, a second determinant algorithm on the same matrices (the
kinetic and slice products are shared; the independent anchor is the stated legacy literal);
(3) mask 15721 on the ring at z = 1 has d_down = d_up / h^(sum s) and a positive weight;
(4) on all 256 fields of the ring at M = 2, r = 3/2, h = 2, z = 1, d_down h^(sum s) = d_up
and no weight is negative; (5) the trace over the full Fock space of the product of the
Fock-space lifts of the potential and bond factors (with the Jordan-Wigner hop sign,
global HS constant removed) equals the sum over all fields of C(s) d_up d_down, for the
2-site bond (16 fields) repulsive and attractive at r = 3/2, h = 2, z = 3/2 as in the
source, and for the triangle (64 fields, 64-dimensional Fock space), which the source does
not run; on the triangle the hop (0, 2) passes site 1, and dropping the
Jordan-Wigner sign breaks the equality (a negative case). On the 2-site bond the sign never
enters, so the 2-site replay alone does not pin the sign convention (legacy reason restated).
Not carried: the Lean pairing arithmetic of FermionSignHubbardProtected (only stored pairs
there) and the prose sublattice identity eta T eta = T^-1 for every bipartite graph.

Part C, meron clusters (TFQM fermion_lie-0/meron-cluster-reconstruction). Spinless U = t
periodic chain, 4 sites, 2 repetitions (4 time slices, 8 plaquettes), q = 3, horizontal
breakup weight (q - 1)/2. All 256 breakup graphs are built, their loop clusters found by
union-find, every cluster orientation (2^k per graph) mapped to occupations (Neel
reference, flipped clusters inverted) and its sign computed from the hop parities. Checked:
every orientation weight equals its graph weight (equal orbit magnitudes; this holds by
construction, since the ensemble writes the graph weight into every orientation, and the
check only refuses data altered afterwards); the sign of every
orientation is the product of the signs of its single-cluster flips (character law); the
signed partition 912 equals the meron-reduced sum (graphs with no meron, weight times 2^k)
and the independent occupation-basis transfer trace; absolute partition 1296, average sign
19/27, 192 negative configurations; the staggered-square numerator 36864 equals its
cluster-improved form. Also replayed: repetitions 1 at q = 3 and repetitions 2 at q = 5/3.

Part D, CAR response inertia (TFQM and PFP wdp_appw_all_m_inertia.rs;
wdp_functional-0/car-response-inertia-m1-4, twin wdp_functional-1/car-response-inertia-all-m).
L = 4 periodic CAR ring, Fock dimension 16, theta = 1/10, step r = 1/(10M), layers
(I + r P0)(I + r P2) and (I + r P1)(I + r P3) alternating over 2M steps, the connected
response G of the 4 * 2M staggered site sources. For M = 1..4: congruence diagonalisation
returns (P, D) with P^T G P = D; an independent checker recomputes P^T G P, refuses unless
it is exactly diagonal and equal to D, and refuses unless det P != 0 (its own elimination);
the sign counts of D are then the inertia by Sylvester's law. Result: (4M, 1, 4M - 1) at
M = 1, 2, 3, 4. Also: the time-staggered vector is an eigenvector with the stated negative
eigenvalue, the partition trace / (1 + r)^M is the stated value, and for M = 1, 2825760 G
equals the integer table of CARResponseWitness entry by entry. TASK: count positive,
negative and zero directions; COMPARISON CLASS: the four depths at theta = 1/10 only;
COST MEASURE: none claimed. Any other depth or theta is refused; no all-M formula is claimed.

Usage: python3 scripts/check_fermion_sign_fixtures.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control
is refused.

AuthorityEffect: None; finite check, exact arithmetic only.
"""
from __future__ import annotations

import argparse
import importlib.util
import itertools
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_CAR = ROOT / "lean4/WitnessedDifference/CARResponseWitness.lean"
LEAN_FIXTURES = ROOT / "lean4/WitnessedDifference/FermionSignFixtures.lean"


class Refusal(Exception):
    """An input or a certificate was rejected."""


def _load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules.setdefault(name, mod)
    spec.loader.exec_module(mod)
    return mod


_EXCHANGE = _load("check_exchange_sign_index", "scripts/check_exchange_sign_index.py")
_TROTTER = _load("trotter_characteristic_polynomials", "scripts/trotter_characteristic_polynomials.py")

LEGACY = {
    "ring_15721_up": Fraction(11072073737867929807204939234025, 2305843009213693952),
    "ring_15721_down": Fraction(-1034021712177776419381618902295, 147573952589676412928),
    "triangle_1281_up": Fraction(2661572208368287551525625, 9223372036854775808),
    "triangle_1281_down": Fraction(-323903084369592224375, 35184372088832),
    "meron": {"signed": 912, "absolute": 1296, "average_sign": Fraction(19, 27),
              "negative": 192, "staggered_square": 36864, "graphs": 256},
    # M: (partition, staggered eigenvalue), TFQM wdp_appw_all_m_inertia.rs test table
    "car": {1: (Fraction(17661, 1100), Fraction(-1, 706440)),
            2: (Fraction(755374987, 47040000), Fraction(-35281, 90644998440)),
            3: (Fraction(1395062306051761, 86870556000000),
                Fraction(-12188547841, 55802492242070440)),
            4: (Fraction(2379246859363301568641, 148151258316800000000),
                Fraction(-14588472130734881, 95169874374532062745640))},
}


# ------------------------------------------------------------------ exact matrices
def exact(x, name="value"):
    if type(x) is int:
        return Fraction(x)
    if type(x) is Fraction:
        return x
    raise Refusal(f"{name}: {x!r} is not an exact int or Fraction")


def check_matrix(M, name="matrix"):
    if not isinstance(M, (list, tuple)) or not M:
        raise Refusal(f"{name}: not a nonempty matrix")
    n = len(M)
    for row in M:
        if not isinstance(row, (list, tuple)) or len(row) != n:
            raise Refusal(f"{name}: not square")
    return [[exact(x, name) for x in row] for row in M]


def eye(n):
    return [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]


def mul(A, B):
    n, m = len(A), len(B[0])
    out = [[Fraction(0)] * m for _ in range(n)]
    for i in range(n):
        Ai, Oi = A[i], out[i]
        for k, a in enumerate(Ai):
            if a:
                Bk = B[k]
                for j in range(m):
                    if Bk[j]:
                        Oi[j] += a * Bk[j]
    return out


def add(A, B):
    return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]


def scale(A, c):
    return [[c * a for a in r] for r in A]


def transpose(A):
    return [list(r) for r in zip(*A)]


def trace(A):
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def det_gauss(M):
    """Determinant by fraction Gaussian elimination."""
    a = [list(r) for r in check_matrix(M, "det")]
    n, det = len(a), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            a[c], a[p] = a[p], a[c]
            det = -det
        det *= a[c][c]
        for r in range(c + 1, n):
            if a[r][c]:
                f = a[r][c] / a[c][c]
                for k in range(c, n):
                    a[r][k] -= f * a[c][k]
    return det


def det_leibniz(M):
    """Determinant by the permutation expansion (independent of det_gauss)."""
    a = check_matrix(M, "det")
    n, total = len(a), Fraction(0)
    for perm in itertools.permutations(range(n)):
        inv = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = Fraction(-1 if inv % 2 else 1)
        for i, j in enumerate(perm):
            term *= a[i][j]
            if not term:
                break
        total += term
    return total


def lean_int_table(path, name):
    """Integer rows of `def <name> ... := [ [..], .. ]` in a Lean file, as text."""
    text = path.read_text(encoding="utf-8")
    m = re.search(r"def " + re.escape(name) + r"\b[^\n]*:=\s*\[(.*?)\]\s*\n\s*\n", text, re.S)
    if not m:
        raise Refusal(f"{path.name}: table {name} not found")
    rows = re.findall(r"\[([^\[\]]*)\]", m.group(1))
    return [[int(x) for x in r.split(",")] for r in rows]


# ------------------------------------------------------------- part A: triangle
TRI_EDGES = ((0, 1), (1, 2), (0, 2))
TRI_BASIS = ((0, 1), (0, 2), (1, 2))


def triangle_hamiltonian():
    """H_{new,old} = sum over hops along the edges of the two-occupant hop amplitude."""
    idx = {c: i for i, c in enumerate(TRI_BASIS)}
    H = [[0] * 3 for _ in range(3)]
    for c in TRI_BASIS:
        for u, v in TRI_EDGES:
            for q, p in ((u, v), (v, u)):
                amp = _EXCHANGE.hop_amplitude(c, q, p)
                if amp is not None:
                    new = tuple(sorted([s for s in c if s != q] + [p]))
                    H[idx[new]][idx[c]] += amp
    return H


def one_body_triangle():
    return [[0 if i == j else -1 for j in range(3)] for i in range(3)]


def two_root_spectrum(H, lo, hi):
    """Spectrum of a symmetric integer matrix annihilated by (H - lo)(H - hi), H not
    scalar: multiplicities from the trace. Refuses when the relation does not hold."""
    n = len(H)
    if any(H[i][j] != H[j][i] for i in range(n) for j in range(n)):
        raise Refusal("not symmetric")
    I = [[int(i == j) for j in range(n)] for i in range(n)]
    A = [[H[i][j] - lo * I[i][j] for j in range(n)] for i in range(n)]
    B = [[H[i][j] - hi * I[i][j] for j in range(n)] for i in range(n)]
    if any(x for r in mul(A, B) for x in r):
        raise Refusal("(H - lo)(H - hi) != 0")
    if all(x == 0 for r in A for x in r) or all(x == 0 for r in B for x in r):
        raise Refusal("H is scalar")
    tr = sum(H[i][i] for i in range(n))
    # a lo + b hi = tr, a + b = n
    b = Fraction(tr - n * lo, hi - lo)
    if b.denominator != 1 or not 0 < b < n:
        raise Refusal("trace inconsistent with the two roots")
    return sorted([lo] * (n - int(b)) + [hi] * int(b))


def nonpositive_gauge_exists(H):
    n = len(H)
    for d in itertools.product((1, -1), repeat=n):
        if all(d[i] * H[i][j] * d[j] <= 0 for i in range(n) for j in range(n) if i != j):
            return True
    return False


def euler_path_census(T):
    n = len(T)
    census = {}
    for seq in itertools.product(range(n), repeat=3):
        w = Fraction(1)
        for k in range(3):
            w *= T[seq[(k + 1) % 3]][seq[k]]
        census[w] = census.get(w, 0) + 1
    return census


def triangle_fixture():
    H = triangle_hamiltonian()
    spec2 = two_root_spectrum(H, -1, 2)
    A1 = one_body_triangle()
    spec1 = two_root_spectrum(A1, -2, 1)
    pair_sums = sorted(spec1[i] + spec1[j] for i, j in itertools.combinations(range(3), 2))
    if pair_sums != spec2:
        raise Refusal("pair sums differ from the two-fermion spectrum")
    cyc = (-H[0][1]) * (-H[1][2]) * (-H[2][0])
    if cyc >= 0:
        raise Refusal("occupation three-cycle not frustrated")
    if nonpositive_gauge_exists(H) or not nonpositive_gauge_exists(A1):
        raise Refusal("gauge verdicts wrong")
    T = [[Fraction(int(i == j)) - Fraction(2, 3) * H[i][j] for j in range(3)] for i in range(3)]
    census = euler_path_census(T)
    expected = {Fraction(1): 3, Fraction(4, 9): 18, Fraction(-8, 27): 6}
    if census != expected:
        raise Refusal(f"path census {census}")
    total = sum(w * c for w, c in census.items())
    T3 = mul(mul(T, T), T)
    eig_sum = 2 * Fraction(5, 3) ** 3 + Fraction(-1, 3) ** 3
    if not (total == trace(T3) == eig_sum == Fraction(249, 27)):
        raise Refusal("Euler sums disagree")
    pos = {w for w in census if w > 0}
    neg = {-w for w in census if w < 0}
    if pos & neg:
        raise Refusal("weight sets overlap")
    # bind to the Lean literal 3T = 3I - 2H
    lean = lean_int_table(LEAN_FIXTURES, "tMat")
    if lean != [[int(3 * x) for x in r] for r in T]:
        raise Refusal("Lean tMat differs from 3T")
    return {"H": H, "spectrum": spec2, "one_body_spectrum": spec1, "census":
            {str(k): v for k, v in census.items()}, "euler_trace": str(total)}


# -------------------------------------------------------------- part B: Hubbard
RING = ((0, 1), (1, 2), (2, 3), (0, 3))


def sorted_bonds(sites, bonds):
    out = []
    for e in bonds:
        if len(e) != 2 or any(type(x) is not int or not 0 <= x < sites for x in e) or e[0] == e[1]:
            raise Refusal("bad bond")
        out.append(tuple(sorted(e)))
    if len(set(out)) != len(out):
        raise Refusal("duplicate bond")
    return sorted(out)


def kinetic(sites, bonds, r):
    r = exact(r, "r")
    if r <= 0:
        raise Refusal("r must be positive")
    c, s = (r + 1 / r) / 2, (r - 1 / r) / 2
    K = eye(sites)
    bl = sorted_bonds(sites, bonds)
    for x, y in bl + bl[::-1]:
        B = eye(sites)
        B[x][x] = B[y][y] = c
        B[x][y] = B[y][x] = s
        K = mul(B, K)
    return K


def check_params(sites, slices, h, z, attractive):
    if type(sites) is not int or type(slices) is not int or sites < 1 or slices < 1:
        raise Refusal("sites and slices must be positive ints")
    h, z = exact(h, "hs"), exact(z, "fugacity")
    if h < 1 or z <= 0 or type(attractive) is not bool:
        raise Refusal("hs >= 1, fugacity > 0 and a bool attractive flag required")
    return h, z


def spin_products(sites, bonds, slices, r, h, z, attractive, mask):
    h, z = check_params(sites, slices, h, z, attractive)
    if type(mask) is not int or not 0 <= mask < 1 << (sites * slices):
        raise Refusal("field mask out of range")
    K = kinetic(sites, bonds, r)
    B = [eye(sites), eye(sites)]
    for t in range(slices):
        for spin in (0, 1):
            V = [[Fraction(0)] * sites for _ in range(sites)]
            for j in range(sites):
                s = 1 if mask >> (t * sites + j) & 1 else -1
                e = s if (attractive or spin == 0) else -s
                V[j][j] = z * h ** e
            B[spin] = mul(mul(K, V), B[spin])
    return [add(eye(sites), b) for b in B]


def field_weight(sites, bonds, slices, r, h, z, attractive, mask, det=det_gauss):
    Mu, Md = spin_products(sites, bonds, slices, r, h, z, attractive, mask)
    du, dd = det(Mu), det(Md)
    sum_s = 2 * bin(mask).count("1") - sites * slices
    pref = exact(h) ** (-sum_s) if attractive else Fraction(1)
    return du, dd, pref * du * dd, sum_s


def hop_sign(state, a, b):
    lo, hi = sorted((a, b))
    between = (state >> (lo + 1)) & ((1 << (hi - lo - 1)) - 1)
    return -1 if bin(between).count("1") % 2 else 1


def fock_trace(sites, bonds, slices, r, h, z, attractive, jw=True):
    """Trace over the 4^sites Fock space (up orbitals then down orbitals) of the product
    of the lifted potential and bond factors; the global HS constant is removed."""
    h, z = check_params(sites, slices, h, z, attractive)
    if sites > 3:
        raise Refusal("dense Fock replay limited to three sites")
    r = exact(r, "r")
    bl = sorted_bonds(sites, bonds)
    dim = 1 << (2 * sites)
    c, s = (r + 1 / r) / 2, (r - 1 / r) / 2
    Mx = eye(dim)
    for _ in range(slices):
        for st in range(dim):
            f = z ** bin(st).count("1")
            for x in range(sites):
                up, dn = st >> x & 1, st >> (sites + x) & 1
                e = up + dn - 1 if attractive else up - dn
                f *= h ** e + h ** (-e)
            Mx[st] = [f * v for v in Mx[st]]
        for x, y in bl + bl[::-1]:
            for spin in (0, 1):
                a, b = x + spin * sites, y + spin * sites
                new = [[Fraction(0)] * dim for _ in range(dim)]
                for st in range(dim):
                    row = Mx[st]
                    if (st >> a ^ st >> b) & 1:
                        tgt = st ^ (1 << a) ^ (1 << b)
                        sg = hop_sign(st, a, b) if jw else 1
                        new[st] = [v + c * w for v, w in zip(new[st], row)]
                        new[tgt] = [v + sg * s * w for v, w in zip(new[tgt], row)]
                    else:
                        new[st] = [v + w for v, w in zip(new[st], row)]
                Mx = new
    return trace(Mx)


def hs_sum(sites, bonds, slices, r, h, z, attractive):
    return sum((field_weight(sites, bonds, slices, r, h, z, attractive, m)[2]
                for m in range(1 << (sites * slices))), Fraction(0))


def verify_witness(sites, bonds, slices, r, h, z, mask, claimed_up, claimed_down):
    """Independent re-check of a claimed negative field: Leibniz determinants."""
    cu, cd = exact(claimed_up, "d_up"), exact(claimed_down, "d_down")
    du, dd, w, _ = field_weight(sites, bonds, slices, r, h, z, False, mask, det=det_leibniz)
    if (du, dd) != (cu, cd):
        raise Refusal("claimed determinants differ from the Leibniz recomputation")
    if not (cu > 0 > cd):
        raise Refusal("claimed pair is not of opposite signs")
    return w


def hubbard_fixture():
    out = {}
    w1 = verify_witness(4, RING, 4, 2, 8, 2, 15721, LEGACY["ring_15721_up"], LEGACY["ring_15721_down"])
    w2 = verify_witness(3, TRI_EDGES, 4, 2, 8, 1, 1281, LEGACY["triangle_1281_up"],
                        LEGACY["triangle_1281_down"])
    g1 = field_weight(4, RING, 4, 2, 8, 2, False, 15721)
    g2 = field_weight(3, TRI_EDGES, 4, 2, 8, 1, False, 1281)
    if (g1[0], g1[1]) != (LEGACY["ring_15721_up"], LEGACY["ring_15721_down"]) or \
            (g2[0], g2[1]) != (LEGACY["triangle_1281_up"], LEGACY["triangle_1281_down"]):
        raise Refusal("Gaussian and Leibniz routes disagree")
    if g2[1] * Fraction(8) ** g2[3] == g2[0]:
        raise Refusal("triangle witness unexpectedly paired")
    out["ring_15721_weight"] = str(w1)
    out["triangle_1281_weight"] = str(w2)
    du, dd, w, ss = field_weight(4, RING, 4, 2, 8, 1, False, 15721)
    if dd * Fraction(8) ** ss != du or w <= 0:
        raise Refusal("mask 15721 at z = 1 is not paired")
    neg = 0
    for m in range(256):
        du, dd, w, ss = field_weight(4, RING, 2, Fraction(3, 2), 2, 1, False, m)
        if dd * Fraction(2) ** ss != du:
            raise Refusal(f"pairing fails at field {m}")
        neg += w < 0
    if neg:
        raise Refusal("negative weight on the half-filled ring")
    out["ring_pairing_fields"] = 256
    replay = {}
    for label, sites, bonds in (("bond2", 2, ((0, 1),)), ("triangle", 3, TRI_EDGES)):
        for attractive in (False, True):
            if label == "triangle" and attractive:
                continue
            direct = fock_trace(sites, bonds, 2, Fraction(3, 2), 2, Fraction(3, 2), attractive)
            aux = hs_sum(sites, bonds, 2, Fraction(3, 2), 2, Fraction(3, 2), attractive)
            if direct != aux:
                raise Refusal(f"HS replay fails on {label}")
            replay[f"{label}_{'attractive' if attractive else 'repulsive'}"] = str(direct)
    out["hs_replay"] = replay
    return out


# ---------------------------------------------------------------- part C: meron
def check_meron_params(sites, reps, q):
    if type(sites) is not int or sites not in (4, 6):
        raise Refusal("4 or 6 sites")
    if type(reps) is not int or reps < 1 or sites * reps > 12:
        raise Refusal("at most 12 plaquettes")
    q = exact(q, "q")
    if q < 1:
        raise Refusal("q must be at least one")
    return q


def plaquettes(sites, reps):
    times = 2 * reps
    out = []
    for t in range(times):
        for x in range(t % 2, sites, 2):
            y = (x + 1) % sites
            t1 = (t + 1) % times
            out.append((t, x, y, (t, x), (t, y), (t1, x), (t1, y)))
    return out


def meron_ensemble(sites=4, reps=2, q=3):
    """Every breakup graph and cluster orientation, as rows (gid, mask, sign, weight)."""
    q = check_meron_params(sites, reps, q)
    times = 2 * reps
    pls = plaquettes(sites, reps)
    hw = (q - 1) / 2
    graphs = []
    for gid in range(1 << len(pls)):
        parent = {(t, x): (t, x) for t in range(times) for x in range(sites)}

        def find(u):
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            return u

        def union(u, v):
            parent[find(u)] = find(v)

        weight = Fraction(1)
        for pid, (_t, _x, _y, a, b, c, d) in enumerate(pls):
            if gid >> pid & 1:
                weight *= hw
                union(a, b)
                union(d, c)
            else:
                union(a, c)
                union(d, b)
        roots = sorted({find(u) for u in parent})
        cl = {u: roots.index(find(u)) for u in parent}
        k = len(roots)
        rows = []
        for mask in range(1 << k):
            state = [0] * times
            for (t, x), ci in cl.items():
                occ = ((1 - x % 2) + (mask >> ci & 1)) % 2
                state[t] |= occ << x
            parity = 0
            for t, x, y, *_ in pls:
                now, nxt = state[t], state[(t + 1) % times]
                if (now >> x & 1) != (nxt >> x & 1):
                    parity += bin(now >> (min(x, y) + 1) & ((1 << (abs(x - y) - 1)) - 1)).count("1")
            sign = -1 if parity % 2 else 1
            obs = sum(Fraction(1 if not (mask >> ci & 1) else -1, 2) for ci in cl.values())
            rows.append((mask, sign, weight, obs))
        sizes = [sum(1 for v in cl.values() if v == i) for i in range(k)]
        graphs.append({"gid": gid, "weight": weight, "k": k, "rows": rows, "sizes": sizes})
    return graphs


def verify_meron(graphs):
    """Character law, equal orbit weights, complete orbits; returns the sums."""
    signed = absolute = reduced = raw_obs = imp_obs = Fraction(0)
    negative = 0
    for g in graphs:
        k, rows = g["k"], g["rows"]
        if sorted(r[0] for r in rows) != list(range(1 << k)):
            raise Refusal(f"graph {g['gid']}: incomplete orbit")
        by = {r[0]: r for r in rows}
        flips = [by[1 << i][1] for i in range(k)]
        for mask, sign, w, obs in rows:
            if w != g["weight"]:
                raise Refusal(f"graph {g['gid']}: unequal orbit weight")
            law = 1
            for i in range(k):
                if mask >> i & 1:
                    law *= flips[i]
            if sign != law:
                raise Refusal(f"graph {g['gid']}: character law fails")
            signed += sign * w
            absolute += w
            raw_obs += sign * w * obs * obs
            negative += sign < 0 and w > 0
        merons = [i for i in range(k) if flips[i] == -1]
        amp = [Fraction(s, 2) for s in g["sizes"]]
        reduced += g["weight"] * (2 ** k if not merons else 0)
        if not merons:
            imp_obs += g["weight"] * 2 ** k * sum(a * a for a in amp)
        elif len(merons) == 2:
            imp_obs += g["weight"] * 2 ** k * 2 * amp[merons[0]] * amp[merons[1]]
    if signed != reduced:
        raise Refusal("meron-reduced sum differs from the signed partition")
    if raw_obs != imp_obs:
        raise Refusal("improved staggered estimator differs")
    return {"signed": signed, "absolute": absolute, "negative": negative,
            "staggered_square": raw_obs, "graphs": len(graphs)}


def meron_transfer_trace(sites, reps, q):
    q = check_meron_params(sites, reps, q)
    dim = 1 << sites
    Mx = eye(dim)
    for t in range(2 * reps):
        for x in range(t % 2, sites, 2):
            y = (x + 1) % sites
            new = [[Fraction(0)] * dim for _ in range(dim)]
            for st in range(dim):
                mixed = (st >> x ^ st >> y) & 1
                dg = (q + 1) / 2 if mixed else Fraction(1)
                new[st] = [v + dg * w for v, w in zip(new[st], Mx[st])]
                if mixed:
                    o = st ^ (1 << x) ^ (1 << y)
                    f = (q - 1) / 2 * hop_sign(st, x, y)
                    new[o] = [v + f * w for v, w in zip(new[o], Mx[st])]
            Mx = new
    return trace(Mx)


def meron_fixture():
    res = {}
    for reps, q in ((2, 3), (1, 3), (2, Fraction(5, 3))):
        s = verify_meron(meron_ensemble(4, reps, q))
        tt = meron_transfer_trace(4, reps, q)
        if s["signed"] != tt:
            raise Refusal(f"transfer trace differs at reps={reps}, q={q}")
        res[f"reps{reps}_q{q}"] = {k: str(v) for k, v in s.items()}
        if (reps, q) == (2, 3):
            L = LEGACY["meron"]
            got = {"signed": s["signed"], "absolute": s["absolute"],
                   "average_sign": s["signed"] / s["absolute"], "negative": s["negative"],
                   "staggered_square": s["staggered_square"], "graphs": s["graphs"]}
            if got != L:
                raise Refusal(f"meron values {got}")
    return res


# ----------------------------------------------------------- part D: CAR inertia
def car_claim_scope(m, theta=Fraction(1, 10), sites=4):
    if sites != 4 or theta != Fraction(1, 10) or type(m) is not int or not 1 <= m <= 4:
        raise Refusal("inertia is recorded only for L=4, theta=1/10, M in 1..4")


def car_response(m, theta=Fraction(1, 10), sites=4):
    car_claim_scope(m, theta, sites)
    dim, _c, _cd, _n, a, P = _TROTTER.get_fock_car_operators()
    diag = [[a[x][s][s] for s in range(dim)] for x in range(4)]
    r = Fraction(1, 10 * m)
    I = eye(dim)
    layer = lambda u, v: mul(add(I, scale(P[u], r)), add(I, scale(P[v], r)))
    K = [layer(0, 2), layer(1, 3)]
    steps = 2 * m
    seg = {}
    for lo in range(steps + 1):
        cur = I
        seg[lo, lo] = cur
        for hi in range(lo + 1, steps + 1):
            cur = mul(K[(hi - 1) % 2], cur)
            seg[lo, hi] = cur
    tr = trace(seg[0, steps])
    if tr == 0:
        raise Refusal("partition trace vanished")
    first = []
    for t in range(steps):
        cyc = mul(seg[0, t], seg[t, steps])
        for x in range(4):
            first.append(sum((cyc[s][s] * diag[x][s] for s in range(dim)), Fraction(0)) / tr)
    n = 4 * steps
    G = [[Fraction(0)] * n for _ in range(n)]
    for i in range(steps):
        for j in range(i, steps):
            h = mul(seg[0, i], seg[j, steps])
            mid = seg[i, j]
            wts = [(p, q, h[p][q] * mid[q][p]) for p in range(dim) for q in range(dim)
                   if h[p][q] and mid[q][p]]
            for x in range(4):
                for y in range(4):
                    sec = sum((w * diag[x][p] * diag[y][q] for p, q, w in wts), Fraction(0))
                    e = sec / tr - first[4 * i + x] * first[4 * j + y]
                    G[4 * i + x][4 * j + y] = G[4 * j + y][4 * i + x] = e
    partition = tr / (1 + r) ** m
    return G, partition


def congruence(G):
    """Congruence diagonalisation: returns (P, D) with P^T G P = diag(D)."""
    a = [list(r) for r in check_matrix(G, "G")]
    n = len(a)
    P = eye(n)
    active = list(range(n))
    while active:
        piv = next((i for i in active if a[i][i] != 0), None)
        if piv is not None:
            active.remove(piv)
            for i in active:
                f = a[i][piv] / a[piv][piv]
                if not f:
                    continue
                for t in range(n):
                    a[i][t] -= f * a[piv][t]
                for t in range(n):
                    a[t][i] -= f * a[t][piv]
                for t in range(n):
                    P[t][i] -= f * P[t][piv]
            continue
        pair = next(((i, j) for x, i in enumerate(active) for j in active[x + 1:] if a[i][j]), None)
        if pair is None:
            break
        i, j = pair
        for t in range(n):
            a[i][t] += a[j][t]
        for t in range(n):
            a[t][i] += a[t][j]
        for t in range(n):
            P[t][i] += P[t][j]
    return P, [a[i][i] for i in range(n)]


def verify_inertia(G, P, D):
    """Independent check of a congruence certificate; returns (pos, neg, zero)."""
    G, P = check_matrix(G, "G"), check_matrix(P, "P")
    if len(P) != len(G) or len(D) != len(G):
        raise Refusal("certificate dimensions differ")
    D = [exact(d, "D") for d in D]
    n = len(G)
    if any(G[i][j] != G[j][i] for i in range(n) for j in range(n)):
        raise Refusal("G not symmetric")
    C = mul(mul(transpose(P), G), P)
    for i in range(n):
        for j in range(n):
            if C[i][j] != (D[i] if i == j else 0):
                raise Refusal("P^T G P differs from diag(D)")
    if det_gauss(P) == 0:
        raise Refusal("P is singular")
    return (sum(d > 0 for d in D), sum(d < 0 for d in D), sum(d == 0 for d in D))


def staggered_eigenvalue(G, m):
    n = len(G)
    v = [Fraction(1 if (i // 4) % 2 == 0 else -1) for i in range(n)]
    gv = [sum((G[i][j] * v[j] for j in range(n)), Fraction(0)) for i in range(n)]
    lam = sum((a * b for a, b in zip(v, gv)), Fraction(0)) / (8 * m)
    if any(gv[i] != lam * v[i] for i in range(n)):
        raise Refusal("staggered vector is not an eigenvector")
    return lam


def car_fixture(depths=(1, 2, 3, 4)):
    rows = {}
    for m in depths:
        G, Z = car_response(m)
        P, D = congruence(G)
        inertia = verify_inertia(G, P, D)
        if inertia != (4 * m, 1, 4 * m - 1):
            raise Refusal(f"inertia at M={m} is {inertia}")
        lam = staggered_eigenvalue(G, m)
        if (Z, lam) != LEGACY["car"][m]:
            raise Refusal(f"partition or eigenvalue differs at M={m}")
        if m == 1:
            table = lean_int_table(LEAN_CAR, "scaledMatrix")
            if [[x * 2825760 for x in r] for r in G] != [[Fraction(x) for x in r] for r in table]:
                raise Refusal("M=1 response differs from CARResponseWitness.scaledMatrix")
        rows[m] = {"inertia": list(inertia), "partition": str(Z), "staggered": str(lam)}
    return rows


# ------------------------------------------------------------------- driver
_CACHE = {}


def _car_m1():
    if "m1" not in _CACHE:
        G, _ = car_response(1)
        _CACHE["m1"] = (G, congruence(G))
    return _CACHE["m1"]


def _valid_cases():
    return [
        ("triangle:spectrum_census_and_gauge", lambda: triangle_fixture()),
        ("hubbard:witnesses_pairing_and_hs_replay", lambda: hubbard_fixture()),
        ("meron:cluster_reconstruction", lambda: meron_fixture()),
        ("car:inertia_m1_to_m4", lambda: car_fixture()),
        ("control:sylvester_small", lambda: [verify_inertia(M, *congruence(M)) for M in
                                             ([[1, 0, 0], [0, -2, 0], [0, 0, 0]],
                                              [[0, 1], [1, 0]], [[0, -3], [-3, 0]])]
         == [(1, 1, 1), (1, 1, 0), (1, 1, 0)] or _fail("small inertia")),
    ]


def _fail(msg):
    raise Refusal(msg)


def _refusal_cases():
    def forged_witness_value():
        verify_witness(4, RING, 4, 2, 8, 2, 15721, LEGACY["ring_15721_up"] + 1,
                       LEGACY["ring_15721_down"])

    def witness_not_opposite():
        du, dd, _w, _s = field_weight(4, RING, 4, 2, 8, 1, False, 15721)
        verify_witness(4, RING, 4, 2, 8, 1, 15721, du, dd)

    def float_fugacity():
        field_weight(4, RING, 2, Fraction(3, 2), 2, 1.0, False, 0)

    def mask_out_of_range():
        field_weight(4, RING, 2, Fraction(3, 2), 2, 1, False, 256)

    def hs_replay_without_jw_sign():
        a = fock_trace(3, TRI_EDGES, 2, Fraction(3, 2), 2, Fraction(3, 2), False, jw=False)
        b = hs_sum(3, TRI_EDGES, 2, Fraction(3, 2), 2, Fraction(3, 2), False)
        if a != b:
            raise Refusal("HS replay without the Jordan-Wigner sign fails")

    def meron_corrupted_sign():
        gs = meron_ensemble(4, 2, 3)
        g = next(g for g in gs if g["k"] >= 2)
        mask, sign, w, obs = g["rows"][3]
        g["rows"][3] = (mask, -sign, w, obs)
        verify_meron(gs)

    def meron_unequal_weight():
        gs = meron_ensemble(4, 2, 3)
        mask, sign, w, obs = gs[0]["rows"][1]
        gs[0]["rows"][1] = (mask, sign, w * 2, obs)
        verify_meron(gs)

    def meron_missing_orientation():
        gs = meron_ensemble(4, 2, 3)
        gs[0]["rows"].pop()
        verify_meron(gs)

    def meron_scope():
        meron_ensemble(4, 0, 3)

    def triangle_wrong_spectrum():
        two_root_spectrum(triangle_hamiltonian(), -1, 3)

    def inertia_forged_diagonal():
        G, (P, D) = _car_m1()
        D2 = list(D)
        i = next(i for i, d in enumerate(D2) if d < 0)
        D2[i] = -D2[i]
        verify_inertia(G, P, D2)

    def inertia_singular_basis():
        G, (P, D) = _car_m1()
        z = next(i for i, d in enumerate(D) if d == 0)
        P2 = [list(r) for r in P]
        for t in range(len(P2)):
            P2[t][z] = Fraction(0)
        verify_inertia(G, P2, D)

    def inertia_float_entry():
        G, (P, D) = _car_m1()
        verify_inertia(G, P, [1.0] + list(D[1:]))

    def car_depth_five():
        car_claim_scope(5)

    def car_other_theta():
        car_claim_scope(1, Fraction(1, 192))

    def car_other_sites():
        car_claim_scope(4, Fraction(1, 10), 8)

    return [("refusal:forged_witness_determinant", forged_witness_value),
            ("refusal:witness_not_opposite_signs", witness_not_opposite),
            ("refusal:float_fugacity", float_fugacity),
            ("refusal:field_mask_out_of_range", mask_out_of_range),
            ("negative:hs_replay_without_jw_sign", hs_replay_without_jw_sign),
            ("refusal:meron_corrupted_sign", meron_corrupted_sign),
            ("refusal:meron_unequal_orbit_weight", meron_unequal_weight),
            ("refusal:meron_missing_orientation", meron_missing_orientation),
            ("refusal:meron_scope", meron_scope),
            ("refusal:triangle_wrong_spectrum", triangle_wrong_spectrum),
            ("refusal:inertia_forged_diagonal", inertia_forged_diagonal),
            ("refusal:inertia_singular_basis", inertia_singular_basis),
            ("refusal:inertia_float_entry", inertia_float_entry),
            ("refusal:car_depth_five", car_depth_five),
            ("refusal:car_other_theta", car_other_theta),
            ("refusal:car_other_sites", car_other_sites)]


def run_cases():
    out = []
    for name, fn in _valid_cases():
        try:
            detail, ok = fn(), True
        except Exception as exc:  # a valid control that fails is a failure
            detail, ok = f"valid control failed: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "accept", "ok": ok,
                    "detail": json.loads(json.dumps(detail, default=str))})
    for name, fn in _refusal_cases():
        try:
            fn()
            detail, ok = "NOT refused", False
        except Refusal as exc:
            detail, ok = f"refused: {exc}", True
        except Exception as exc:  # wrong failure type is not a refusal
            detail, ok = f"crashed instead of refusing: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "refuse", "ok": ok, "detail": detail})
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    res = run_cases()
    good = all(r["ok"] for r in res)
    if args.json:
        print(json.dumps({"label": "FINITE_COMPUTATION", "ok": good, "cases": res}, indent=1))
    else:
        for r in res:
            print(f"{'ok  ' if r['ok'] else 'FAIL'} {r['case']}: {json.dumps(r['detail'])[:300]}")
        na = sum(r["expect"] == "accept" for r in res)
        nr = sum(r["expect"] == "refuse" for r in res)
        print(f"summary: {sum(r['ok'] for r in res)}/{len(res)} cases ok "
              f"({na} valid accepted, {nr} adversarial refused) FINITE_COMPUTATION: "
              f"{'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
