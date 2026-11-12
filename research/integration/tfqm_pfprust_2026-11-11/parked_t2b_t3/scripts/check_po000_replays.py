#!/usr/bin/env python3
"""Exact replays of the PO-000 24 g^2 chain: family floors, counting constants, two
certified wrong-variant counterexamples, the sharpness probe, the observer rank criterion.
Every figure is FINITE_COMPUTATION over exact Fractions and Gaussian rationals.

Sources (read-only references, reconstructed from the stated claims; nothing is copied):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795, code/rust/src/wdp/po000_24g2.rs
  (`counting_constants`, `lemma54_residual_coeff`, `theorem55_remainder_coeff`,
  `strong_field_pair`, `zz_product_pair`, `xx_pair`, `damped_pair`, the tests
  `negative_missing_field_in_g_is_a_certified_counterexample`,
  `negative_raw_commutator_rate_is_a_certified_counterexample`,
  `negative_constant_23_is_not_caught_on_these_instances`,
  `unit_lindblad_counting_yields_12_and_6`) and po000_24g2.md (coverage table);
  code/rust/src/functional/finite_family_bound.rs (`certify_uniform_family`);
  code/rust/src/local_green_global_red_lggr/lggr_v.rs (`check_soundness`,
  `verify_unsoundness_witness`, the 729 x 9 grid test).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120,
  code/rust/core_ooutwire_primitives/src/alpha_projection_obstruction/family_bound.rs
  (`receipt_family`) and observer_carriers.rs (`coupled_carrier_certificate`,
  `quotient_witness`).
The Lean side of the same slice is lean4/WitnessedDifference/Po000ProjectionCountermodels.lean.

Method, differences from the source recorded and not hidden.
1. Family floors (Corollary 5.1.A on a supplied family): premises audited, refusals returned
   as data, floors computed exactly; `verify_family` recomputes every row from the members and
   premises without calling `certify_family`, so a forged row is refused.
2. Counting constants: `2, 8, 24, 48, 24` (unit 2) and `1, 2, 6, 12, 6` (unit 1) from the counting
   rule; the Lemma 5.4 route `||F^(j)|| <= 2^(j+1) (j+1)! g^j` for j <= 8 and
   `R_J = 2^(J+2) (J+2)` for J = 1..6; `6 (2g)^2 = 24 g^2`.
3. Two-qubit instances on |00> with H = J XX + h (Z I + I Z) (xx_pair: J = 1, h = 0;
   strong_field_pair: J = 1/40, h = 1). The source encloses D_e(t) by a truncated Taylor series
   of the full state with Sturm-certified trace norms. Here a closed form is used instead and
   each step is checked exactly: H maps span{|00>, |11>} into itself with block
   [[2h, J], [J, -2h]], whose square is omega^2 I with omega^2 = 4h^2 + J^2 (exact), so the
   |11> amplitude of exp(-iHt)|00> is -i (J/omega) sin(omega t) and q = J^2 sin^2(omega t)/omega^2
   (the matrix exponential of a block with square omega^2 I is cited, not computed); for a
   state a|00> + b|11> with |a|^2 = p, |b|^2 = q the trace norm of rho - rho_a (x) rho_b is
   2 sqrt(pq) + 2 pq (derived from the Schmidt form and checked exactly on 4 Gaussian-rational
   sample states by an explicit eigen-decomposition; the general formula is not checked). sqrt enclosures are DER-179's `sqrt_point`
   (scripts/ftc_rational_intervals.py); sin enclosures are written here (alternating Taylor
   bracket), and every certificate is re-checked by `verify_defect_certificate`, which uses
   its own Lagrange-remainder sin bound and squares for sqrt, never the builder.
   nu_e = ||Q_e L_e||_1 and the raw rate ||L_e||_1 are exact: the matrix M is Hermitian with
   M^2 = c^2 P and P^2 = P, so ||M||_1 = c tr P (`verify_square_projector`).
4. Wrong variants (certified violations, D_hi < rate_lo t - 24 g_hi^2 t^2): strong_field_pair at
   t = 4/5 with g_bond = 1/40 (fields dropped from g); zz_product_pair (H = ZZ on |0>|+>) at
   t = 1/50 with the raw rate 2 (D = 0 because ZZ acts as I (x) Z on |0> (x) C^2, checked exactly).
   The correct forms (g = 41/40; nu_e = 0) hold, lower and two-sided.
5. Sharpness probe: on xx_pair and strong_field_pair at t in {1/100, 1/10} the needed constant
   |D - nu t| / (g^2 t^2) is enclosed; its maximum lies below 2 (xx_pair at t = 1/100; the
   certified upper end, rounded up, is below 1.98641, consistent with the source's printed
   bound 1987/1000). The source probe (`hamiltonian_instances`) covers five instances:
   xx_pair, tfim_chain4, mixed_chain3, tangent_pair, strong_field_pair; the three
   tfim_chain4, mixed_chain3 and tangent_pair are not replayed here (a count of seven
   instances for the probe is wrong). So a 23 g^2, or a 2 g^2, constant passes these instances:
   24 is sufficient here and is not shown sharp.
6. Lindblad strength on damped_pair: Lambda* = max_v sum s_X = 3/2 exactly (s_X = 2||h_X|| +
   2 sum gamma ||L||^2 with exact operator norms); without jumps Lambda* = 1 = 2g. The source's
   lower bound D >= nu t - 6 Lambda*^2 t^2 at four times needs the Lindblad evolution and is not
   replayed.
7. Observer criterion (LGGR V): for all D in {-1,0,1}^(2x3) and Q in {-1,0,1}^(1x2), rank(QD)
   and rank(D) by exact elimination (`rank_exact` of scripts/check_cycle_balance_phi1.py) agree
   with the integer-minor formulas; sound (rank equality) iff every kernel vector of QD lies in
   ker D (im D meets ker Q only in 0); every unsound case gets a witness v with Dv != 0 and
   QDv = 0, re-checked by `verify_unsoundness_witness`. The coupled carrier of 7.4.7-B:
   ker(O D) has dimension 4 and lies in ker D while each edge's joint kernel has dimension 1.
   The quotient witness: min |1 + a| + |a - 1| over a in [-8, 8] step 1/8 is 2.

Not checked: the general theorem for every graph and every t; the branch inequality
||ad_H^2(A_S)|| <= c2(S); the instances not named above; anything real-valued beyond the
certified rational enclosures listed.

Usage: python3 scripts/check_po000_replays.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control
is refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from fractions import Fraction as F
from math import comb, factorial, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import ftc_rational_intervals as ri  # noqa: E402  (DER-179 enclosures)

_spec = importlib.util.spec_from_file_location("cycle_balance_phi1_po000",
                                               ROOT / "scripts/check_cycle_balance_phi1.py")
_cb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_cb)
rank_exact = _cb.rank_exact

LABEL = "FINITE_COMPUTATION"


class Refusal(Exception):
    """An input or a certificate was rejected."""


class CheckFailure(Exception):
    """A valid control did not produce the expected value."""


def need(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def q(x, name="value"):
    """Exact rational; floats and bools are refused."""
    if isinstance(x, bool) or isinstance(x, float):
        raise Refusal(f"{name}: {type(x).__name__} is not exact")
    if isinstance(x, (int, F)):
        return F(x)
    raise Refusal(f"{name}: {x!r} is not an exact rational")


# ---------------------------------------------------------------- 1. family floors
def certify_family(members, premises, t):
    """members: list of dicts (id, sites, edges, g, rates); premises: (g*, eta*, nu*, a*)."""
    gs, es, ns, as_ = (q(x, "premise") for x in premises)
    t = q(t, "time")
    mem = []
    for m in members:
        if m["sites"] <= 0 or m["edges"] <= 0 or type(m["sites"]) is not int or type(m["edges"]) is not int:
            raise Refusal("site and edge counts must be positive integers")
        rates = [q(r, "rate") for r in m["rates"]]
        g = q(m["g"], "g")
        if g < 0 or any(r < 0 for r in rates):
            raise Refusal("negative norm or rate")
        if len(rates) > m["edges"]:
            raise Refusal("more active edges than edges")
        mem.append({"id": m["id"], "sites": m["sites"], "edges": m["edges"], "g": g, "rates": rates})
    refusals = []
    for v, code in ((gs, "g_star_not_positive"), (es, "eta_star_not_positive"),
                    (ns, "nu_star_not_positive"), (as_, "a_star_not_positive")):
        if v <= 0:
            refusals.append((code, None))
    if es > 1:
        refusals.append(("eta_star_exceeds_one", None))
    if not mem:
        refusals.append(("empty_family", None))
    if t <= 0:
        refusals.append(("time_not_positive", None))
    if len({m["id"] for m in mem}) != len(mem):
        refusals.append(("duplicate_system_id", None))
    for m in mem:
        if m["g"] > gs:
            refusals.append(("interaction_bound_failed", m["id"]))
        if F(len(m["rates"]), m["edges"]) < es:
            refusals.append(("active_density_failed", m["id"]))
        if not m["rates"]:
            refusals.append(("no_active_edges", m["id"]))
        elif min(m["rates"]) < ns:
            refusals.append(("active_rate_failed", m["id"]))
        if F(m["edges"], m["sites"]) < as_:
            refusals.append(("edge_site_density_failed", m["id"]))
    window = ns / (48 * gs * gs) if gs > 0 and ns > 0 else None
    if window is not None and t > window:
        refusals.append(("outside_uniform_window", None))
    cert = {"members": mem, "premises": (gs, es, ns, as_), "time": t, "window": window,
            "accepted": not refusals, "refusals": refusals}
    if refusals:
        cert.update(poly=None, edge_floor=None, site_floor=None, half_slope=None, member_bounds=[])
        return cert
    poly = ns * t - 24 * gs * gs * t * t
    cert.update(poly=poly, edge_floor=es * poly, site_floor=as_ * es * poly,
                half_slope=as_ * es * ns * t / 2,
                member_bounds=[(m["id"], F(len(m["rates"]), m["edges"]) * poly,
                                len(m["rates"]) * poly / m["sites"]) for m in mem])
    return cert


def _audit_premises(cert):
    """Verifier-side premise audit: the set of refusal codes that hold (independent of
    certify_family). Malformed members are refused, not crashed on."""
    try:
        gs, es, ns, as_ = cert["premises"]
        t, members = cert["time"], cert["members"]
    except (KeyError, TypeError, ValueError):
        raise Refusal("malformed family certificate")
    for v in (gs, es, ns, as_, t):
        if type(v) not in (int, F):
            raise Refusal("premise or time is not an exact rational")
    codes = set()
    if gs <= 0 or es <= 0 or ns <= 0 or as_ <= 0:
        codes.add("premise_not_positive")
    if es > 1:
        codes.add("eta_star_exceeds_one")
    if not members:
        codes.add("empty_family")
    if t <= 0:
        codes.add("time_not_positive")
    if gs > 0 and ns > 0 and t * 48 * gs * gs > ns:
        codes.add("outside_uniform_window")
    if len({m.get("id") for m in members}) != len(members):
        codes.add("duplicate_system_id")
    for m in members:
        rates, edges, sites = m.get("rates"), m.get("edges"), m.get("sites")
        if type(edges) is not int or type(sites) is not int or edges <= 0 or sites <= 0 \
                or not isinstance(rates, list) or any(type(r) not in (int, F) for r in rates):
            raise Refusal(f"member {m.get('id')} is malformed")
        if len(rates) > edges:
            raise Refusal(f"member {m.get('id')} has more active edges than edges")
        if m["g"] > gs:
            codes.add("interaction_bound_failed")
        if len(rates) < es * edges:
            codes.add("active_density_failed")
        if not rates:
            codes.add("no_active_edges")
        elif min(rates) < ns:
            codes.add("active_rate_failed")
        if edges < as_ * sites:
            codes.add("edge_site_density_failed")
    return codes


def verify_family(cert):
    """Independent recheck of a family certificate (does not call certify_family): a refusal
    must name premises that really fail, an acceptance must have none fail, and every
    accepted value is recomputed."""
    codes = _audit_premises(cert)
    gs, es, ns, as_ = cert["premises"]
    t = cert["time"]
    if not cert["accepted"]:
        if cert["poly"] is not None or cert["member_bounds"]:
            raise Refusal("a refused certificate carries conclusion data")
        named = {c for c, _ in cert["refusals"]}
        named = {"premise_not_positive" if c.endswith("_not_positive") and c != "time_not_positive"
                 else c for c in named}
        if not codes:
            raise Refusal("forged refusal: every premise holds")
        if named != codes:
            raise Refusal("refusal codes do not match the failing premises")
        return
    if codes:
        raise Refusal("accepted certificate with failing premises: " + ", ".join(sorted(codes)))
    if cert["window"] * 48 * gs * gs != ns:
        raise Refusal("forged window")
    p = ns * t - 24 * gs * gs * t * t
    if cert["poly"] != p:
        raise Refusal("forged polynomial")
    if cert["edge_floor"] != es * p or cert["site_floor"] != as_ * es * p:
        raise Refusal("forged floor")
    if 2 * cert["half_slope"] != as_ * es * ns * t:
        raise Refusal("forged half-slope floor")
    if 2 * p < ns * t:
        raise Refusal("half-slope inequality fails inside the window")
    rows = [(m["id"], F(len(m["rates"]), m["edges"]) * p, len(m["rates"]) * p / m["sites"])
            for m in cert["members"]]
    if cert["member_bounds"] != rows:
        raise Refusal("forged member bound")


def receipt_family():
    return ([{"id": "N4", "sites": 4, "edges": 4, "g": 2, "rates": [3, 4]},
             {"id": "N6", "sites": 6, "edges": 9, "g": F(3, 2), "rates": [3, 3, 4, 4, 5, 5]}],
            (2, F(1, 2), 3, 1))


# ---------------------------------------------------------------- 2. counting constants
def counting_constants(unit, k_max):
    first = unit * 1
    second_one = (unit * 1) * (unit * (1 + k_max - 1))
    second_two = (unit * 2) * (unit * (2 + k_max - 1))
    residual = second_two + second_one + 2 * first * first + second_one
    return first, second_one, second_two, residual, F(residual, 2)


def lemma54_site(k, j):
    out = 1
    for r in range(j):
        out *= 2 * (k + r)
    return out


def lemma54_residual(j):
    return lemma54_site(2, j) + sum(comb(j, m) * lemma54_site(1, m) * lemma54_site(1, j - m)
                                    for m in range(j + 1))


# ---------------------------------------------------------------- 3. Gaussian-rational matrices
def cx(re, im=0):
    return (F(re), F(im))


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def conj(a):
    return (a[0], -a[1])


Z0 = cx(0)


def mat(rows):
    return [[cx(*e) if isinstance(e, tuple) else cx(e) for e in r] for r in rows]


def mmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            s = Z0
            for t in range(k):
                s = cadd(s, cmul(A[i][t], B[t][j]))
            row.append(s)
        out.append(row)
    return out


def madd(A, B):
    return [[cadd(a, b) for a, b in zip(r, s)] for r, s in zip(A, B)]


def mscale(c, A):
    return [[cmul(c, a) for a in r] for r in A]


def msub(A, B):
    return madd(A, mscale(cx(-1), B))


def dagger(A):
    return [[conj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]


def kron(A, B):
    return [[cmul(A[i // len(B)][j // len(B[0])], B[i % len(B)][j % len(B[0])])
             for j in range(len(A[0]) * len(B[0]))] for i in range(len(A) * len(B))]


def trace(A):
    s = Z0
    for i in range(len(A)):
        s = cadd(s, A[i][i])
    return s


def is_zero(A):
    return all(e == Z0 for r in A for e in r)


def ptrace_b(M):
    """Tr_b of a 4 x 4 two-qubit matrix (basis |ab>, index 2a + b)."""
    return [[cadd(M[2 * a][2 * c], M[2 * a + 1][2 * c + 1]) for c in range(2)] for a in range(2)]


def ptrace_a(M):
    return [[cadd(M[b][d], M[2 + b][2 + d]) for d in range(2)] for b in range(2)]


def comm(A, B):
    return msub(mmul(A, B), mmul(B, A))


I2 = mat([[1, 0], [0, 1]])
X = mat([[0, 1], [1, 0]])
Zp = mat([[1, 0], [0, -1]])
NEG_I = cx(0, -1)


def check_matrix(M, name):
    if not isinstance(M, list) or not M or any(not isinstance(r, list) or len(r) != len(M) for r in M):
        raise Refusal(f"{name}: not a square matrix")
    for r in M:
        for e in r:
            if not (isinstance(e, tuple) and len(e) == 2 and all(type(v) is F for v in e)):
                raise Refusal(f"{name}: entry {e!r} is not a Gaussian rational")


def verify_square_projector(M, c):
    """Hermitian M with M^2 = c^2 P, P^2 = P, c > 0: returns (||M||_1, ||M||_op) = (c tr P, c),
    exact. Refuses otherwise."""
    check_matrix(M, "M")
    c = q(c, "c")
    if c <= 0:
        raise Refusal("c must be positive")
    if dagger(M) != M:
        raise Refusal("M is not Hermitian")
    M2 = mmul(M, M)
    P = mscale(cx(1 / (c * c)), M2)
    if mmul(P, P) != P:
        raise Refusal("forged square-projector certificate: M^2 / c^2 is not idempotent")
    tr = trace(P)
    if tr[1] != 0 or tr[0].denominator != 1 or tr[0] <= 0:
        raise Refusal("tr P is not a positive integer")
    return c * tr[0], c


def two_qubit_hamiltonian(J, h):
    return madd(mscale(cx(J), kron(X, X)), mscale(cx(h), madd(kron(Zp, I2), kron(I2, Zp))))


def edge_rates(H, rho):
    """L_e = -i[H, rho], P_e L_e, n_e = Q_e L_e for a two-site system (the edge is the whole system)."""
    L = mscale(NEG_I, comm(H, rho))
    ra, rb = ptrace_b(rho), ptrace_a(rho)
    PL = madd(kron(ptrace_b(L), rb), kron(ra, ptrace_a(L)))
    return L, PL, msub(L, PL)


def block_on_00_11(H):
    """The block of H on span{|00>, |11>} after checking that H maps the span into itself."""
    for col in (0, 3):
        if H[1][col] != Z0 or H[2][col] != Z0:
            raise Refusal("H does not keep span{|00>, |11>}")
    return [[H[0][0], H[0][3]], [H[3][0], H[3][3]]]


# ---------------------------------------------------------------- sin enclosures
def sin_point(x, order=24):
    """Alternating Taylor bracket: for |x| <= 4 every term after the first `order` >= 4 terms
    is smaller in absolute value than the one before (x^2 < (2k+2)(2k+3) for k >= 2), so the
    last two partial sums bracket sin x (Leibniz tail estimate)."""
    x = q(x, "x")
    if type(order) is not int or order < 4:
        raise Refusal("sin order must be an int >= 4")
    if abs(x) > 4:
        raise Refusal("sin_point needs |x| <= 4 (alternating bracket)")
    term, total, partials = x, F(0), []
    for k in range(order):
        total += term
        partials.append(total)
        term = -term * x * x / ((2 * k + 2) * (2 * k + 3))
    return ri.round_out(min(partials[-2], partials[-1]), max(partials[-2], partials[-1]))


def sin_interval(lo, hi, order=24):
    """sin on [lo, hi]: the bracket at lo widened by the Lipschitz bound |sin' | <= 1."""
    if lo > hi:
        raise Refusal("empty interval")
    a, b = sin_point(lo, order)
    w = hi - lo
    return a - w, b + w


def verifier_sin_bounds(lo, hi, n=61):
    """Independent sin enclosure on [lo, hi]: Taylor polynomial of degree n at lo with the
    Lagrange remainder |lo|^(n+1)/(n+1)! (valid for every real lo), widened by hi - lo."""
    s, term = F(0), lo
    for k in range(0, n + 1, 2):
        s += term if (k // 2) % 2 == 0 else -term
        term = term * lo * lo / ((k + 2) * (k + 3))
    rem = abs(lo) ** (n + 1) / factorial(n + 1)
    w = hi - lo
    return s - rem - w, s + rem + w


# ---------------------------------------------------------------- defect certificates
def build_defect_certificate(J, h, t):
    """D(t) for H = J XX + h (Z I + I Z) on |00>: closed form 2 sqrt(pq) + 2 pq."""
    J, h, t = q(J, "J"), q(h, "h"), q(t, "t")
    if t <= 0 or J <= 0:
        raise Refusal("t and J must be positive")
    blk = block_on_00_11(two_qubit_hamiltonian(J, h))
    sq = mmul(blk, blk)
    omega2 = sq[0][0][0]
    if sq != [[cx(omega2), Z0], [Z0, cx(omega2)]]:
        raise Refusal("the block does not square to a multiple of I")
    wlo, whi = ri.sqrt_point(omega2)
    slo, shi = sin_interval(wlo * t, whi * t)
    if slo <= 0:
        raise Refusal("sin enclosure not positive; closed-form monotonicity needs sin > 0")
    qlo, qhi = J * J * slo * slo / omega2, J * J * shi * shi / omega2
    if qhi > F(1, 2):
        raise Refusal("q above 1/2: pq is not monotone on the enclosure")
    rlo = ri.sqrt_point((1 - qlo) * qlo)[0]
    rhi = ri.sqrt_point((1 - qhi) * qhi)[1]
    return {"J": J, "h": h, "t": t, "omega2": omega2, "omega": (wlo, whi), "sin": (slo, shi),
            "q": (qlo, qhi), "r": (rlo, rhi),
            "D": (2 * rlo + 2 * (1 - qlo) * qlo, 2 * rhi + 2 * (1 - qhi) * qhi)}


def verify_defect_certificate(c):
    """Recheck every step from J, h, t (does not call build_defect_certificate)."""
    J, h, t = c["J"], c["h"], c["t"]
    for v in (J, h, t, c["omega2"], *c["omega"], *c["sin"], *c["q"], *c["r"], *c["D"]):
        if type(v) is not F:
            raise Refusal("certificate entry is not an exact Fraction")
    wlo, whi = c["omega"]
    slo, shi = c["sin"]
    qlo, qhi = c["q"]
    rlo, rhi = c["r"]
    dlo, dhi = c["D"]
    if not (t > 0 and J > 0):
        raise Refusal("t and J must be positive")
    if not (0 <= wlo <= whi and 0 < slo <= shi and 0 <= qlo <= qhi <= F(1, 2)
            and 0 <= rlo <= rhi and 0 <= dlo <= dhi):
        raise Refusal("interval ends out of order or of the wrong sign")
    H = madd(mscale(cx(J), kron(X, X)), mscale(cx(h), madd(kron(Zp, I2), kron(I2, Zp))))
    if [[H[0][0], H[0][3]], [H[3][0], H[3][3]]] != [[cx(2 * h), cx(J)], [cx(J), cx(-2 * h)]] \
            or any(H[i][j] != Z0 for i in (1, 2) for j in (0, 3)):
        raise Refusal("Hamiltonian block mismatch")
    if c["omega2"] != 4 * h * h + J * J:
        raise Refusal("forged omega^2")
    wlo, whi = c["omega"]
    if wlo < 0 or wlo * wlo > c["omega2"] or whi * whi < c["omega2"]:
        raise Refusal("forged sqrt enclosure of omega^2")
    vlo, vhi = verifier_sin_bounds(wlo * t, whi * t)
    slo, shi = c["sin"]
    if not (0 < slo <= vlo and shi >= vhi):
        raise Refusal("forged sin enclosure")
    qlo, qhi = c["q"]
    if qlo > J * J * slo * slo / c["omega2"] or qhi < J * J * shi * shi / c["omega2"] or qhi > F(1, 2):
        raise Refusal("forged q enclosure")
    rlo, rhi = c["r"]
    if rlo < 0 or rlo * rlo > (1 - qlo) * qlo or rhi * rhi < (1 - qhi) * qhi:
        raise Refusal("forged sqrt(pq) enclosure")
    dlo, dhi = c["D"]
    if dlo > 2 * rlo + 2 * (1 - qlo) * qlo or dhi < 2 * rhi + 2 * (1 - qhi) * qhi or dlo < 0:
        raise Refusal("forged defect enclosure")
    return dlo, dhi


def check_bound(d, rate, g, t, coeff=24):
    """(lower_holds, two_sided_holds, lower_violated) with worst-case endpoints; rate, g exact."""
    rem = coeff * g * g * t * t
    lower_holds = d[0] >= rate * t - rem
    two_sided = d[1] - rate * t <= rem and rate * t - d[0] <= rem
    violated = d[1] < rate * t - rem
    return lower_holds, two_sided, violated


def rational_sqrt(x):
    """Exact square root of a non-negative Fraction when it is rational, else None."""
    if x < 0:
        return None
    n, d = isqrt(x.numerator), isqrt(x.denominator)
    return F(n, d) if n * n == x.numerator and d * d == x.denominator else None


def schmidt_trace_norm_sample(a, b):
    """For |psi> = a|00> + b|11> (Gaussian rationals, |a|^2 + |b|^2 = 1, |ab| rational): build
    Delta = rho - rho_a (x) rho_b and check Delta = sum lambda_k v_k v_k^dagger with explicit
    orthogonal eigenvectors; return the trace norm sum |lambda_k|."""
    p, qq = a[0] ** 2 + a[1] ** 2, b[0] ** 2 + b[1] ** 2
    if p + qq != 1:
        raise Refusal("not normalized")
    psi = [[a], [Z0], [Z0], [b]]
    rho = mmul(psi, dagger(psi))
    delta = msub(rho, kron(ptrace_b(rho), ptrace_a(rho)))
    ab = cmul(a, conj(b))
    sp, sq = rational_sqrt(p), rational_sqrt(qq)
    if sp is None or sq is None:
        raise Refusal("sample needs rational |a| and |b|")
    s = sp * sq
    phase = cx(ab[0] / s, ab[1] / s)  # ab / |ab|
    vecs = [([[cx(1)], [Z0], [Z0], [conj(phase)]], p * qq + s),
            ([[cx(1)], [Z0], [Z0], [cmul(cx(-1), conj(phase))]], p * qq - s),
            ([[Z0], [cx(1)], [Z0], [Z0]], -p * qq), ([[Z0], [Z0], [cx(1)], [Z0]], -p * qq)]
    rebuilt = [[Z0] * 4 for _ in range(4)]
    for v, lam in vecs:
        nrm = sum(e[0][0] ** 2 + e[0][1] ** 2 for e in v)
        rebuilt = madd(rebuilt, mscale(cx(lam / nrm), mmul(v, dagger(v))))
    if rebuilt != delta:
        raise Refusal("eigen-decomposition does not rebuild Delta")
    return sum(abs(lam) for _, lam in vecs), p, qq, s


# ---------------------------------------------------------------- 7. observer criterion
def nullspace(A):
    """Basis of ker A over Q (RREF, free columns)."""
    m, n = len(A), len(A[0])
    M = [[F(x) for x in r] for r in A]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    basis = []
    for free in (c for c in range(n) if c not in piv):
        v = [F(0)] * n
        v[free] = F(1)
        for i, c in enumerate(piv):
            v[c] = -M[i][free]
        basis.append(v)
    return basis


def matvec(A, v):
    return [sum(F(a) * b for a, b in zip(r, v)) for r in A]


def matmul_int(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def check_soundness(D, Qm):
    qd = matmul_int(Qm, D)
    rd, rqd = rank_exact(D), rank_exact(qd)
    if rd == rqd:
        return {"sound": True, "d_rank": rd, "qd_rank": rqd, "witness": None}
    for v in nullspace(qd):
        if any(matvec(D, v)):
            return {"sound": False, "d_rank": rd, "qd_rank": rqd, "witness": v}
    raise CheckFailure("rank(QD) < rank(D) but no witness found")


def verify_unsoundness_witness(D, Qm, v):
    if len(v) != len(D[0]) or any(type(x) not in (int, F) for x in v):
        raise Refusal("witness has the wrong length or a non-rational entry")
    dv = matvec(D, v)
    if not any(dv):
        raise Refusal("forged witness: D v = 0")
    if any(matvec(Qm, dv)):
        raise Refusal("forged witness: Q D v != 0")


def ternary(code, count):
    out = []
    for _ in range(count):
        out.append(code % 3 - 1)
        code //= 3
    return out


def soundness_grid():
    sound = unsound = 0
    for dc in range(729):
        e = ternary(dc, 6)
        D = [e[:3], e[3:]]
        minor = any(e[i] * e[3 + j] != e[j] * e[3 + i] for i in range(3) for j in range(i + 1, 3))
        exp_rd = 2 if minor else int(any(e))
        for qc in range(9):
            o = ternary(qc, 2)
            exp_rqd = int(any(o[0] * e[j] + o[1] * e[3 + j] != 0 for j in range(3)))
            r = check_soundness(D, [o])
            need((r["d_rank"], r["qd_rank"]) == (exp_rd, exp_rqd), f"rank mismatch D={e} Q={o}")
            kers = nullspace(matmul_int([o], D))
            meet_trivial = all(not any(matvec(D, v)) for v in kers)
            need(r["sound"] == meet_trivial, f"criterion mismatch D={e} Q={o}")
            if r["sound"]:
                sound += 1
            else:
                verify_unsoundness_witness(D, [o], r["witness"])
                unsound += 1
    return sound, unsound


def coupled_carrier():
    # sections C0 = (u1, u2, x) in R^2 each (sorted nodes), edges x->u1, x->u2, restrictions 0:
    # defect_e = 0 * s(u_i) - s(x).
    D = [[0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, -1], [0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, -1]]
    O = [[0, 1, 0, 0], [0, 0, 1, 0]]  # observer 1: coordinate 2 of edge 1; observer 2: coordinate 1 of edge 2
    ker = nullspace(matmul_int(O, D))
    need(len(ker) == 4, "dim ker(O D) = 4")
    need(all(not any(matvec(D, v)) for v in ker), "ker(O D) inside ker D")
    need(len(nullspace([[0, 1]])) == 1 and len(nullspace([[1, 0]])) == 1, "each joint kernel has dimension 1")
    red = [0, 0, 0, 0, 1, 2]
    mass = sum(abs(x) for x in matvec(D, red))
    need(mass == 6 and any(matvec(O, matvec(D, red))), "red instance: I = 6, not All-Green")
    return "dim ker(OD) = 4, ker(OD) in ker D, joint kernels of dimension 1, red instance I = 6"


# ---------------------------------------------------------------- cases
def strong_field():
    return two_qubit_hamiltonian(F(1, 40), 1)


KET00 = mat([[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]])
PLUS = mat([[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]])
KET0 = mat([[1, 0], [0, 0]])


def _valid_cases():
    def family():
        members, premises = receipt_family()
        c = certify_family(members, premises, F(1, 64))
        verify_family(c)
        need(c["accepted"] and c["window"] == F(1, 64), "window 1/64")
        need(c["poly"] == F(3, 128), "polynomial 3/128")
        need(c["edge_floor"] == c["site_floor"] == c["half_slope"] == F(3, 256), "floors 3/256")
        need(c["member_bounds"][1][2] == F(3, 128), "N6 site bound 3/128")
        return "window 1/64, polynomial 3/128, edge/site/half-slope floors 3/256, N6 site bound 3/128"

    def family_refusals_as_data():
        members, premises = receipt_family()
        late = certify_family(members, premises, F(1, 32))
        verify_family(late)
        need(not late["accepted"] and late["refusals"] == [("outside_uniform_window", None)], "late")
        weak = [dict(members[0], rates=[1, 4]), members[1]]
        w = certify_family(weak, premises, F(1, 64))
        need(("active_rate_failed", "N4") in w["refusals"] and w["poly"] is None, "weak rates")
        dup = certify_family([members[0], members[0]], premises, F(1, 64))
        need(("duplicate_system_id", None) in dup["refusals"], "duplicate")
        none = certify_family([dict(members[0], rates=[])], premises, F(1, 32))
        need({"no_active_edges", "active_density_failed", "outside_uniform_window"}
             <= {r[0] for r in none["refusals"]}, "empty active set")
        for c in (w, dup, none):
            verify_family(c)
        return "outside window, active_rate_failed (N4), duplicate id, no active edges: refused as data, refusals re-audited"

    def half_slope_grid():
        for nu in (F(1), F(3), F(1, 20)):
            for g in (F(1, 40), F(1), F(5, 2)):
                w = nu / (48 * g * g)
                for k in range(0, 9):
                    t = w * k / 8
                    need(nu * t - 24 * g * g * t * t >= nu * t / 2, "half slope inside the window")
                need(nu * (2 * w) - 24 * g * g * (2 * w) ** 2 == 0, "polynomial vanishes at twice the window")
        return "nu t - 24 g^2 t^2 >= nu t / 2 at 9 times per window on 9 (nu, g) pairs; zero at 2x window"

    def counting():
        need(counting_constants(2, 2) == (2, 8, 24, 48, F(24)), "Hamiltonian constants")
        need(counting_constants(1, 2) == (1, 2, 6, 12, F(6)), "Lindblad constants")
        need(counting_constants(2, 2)[4] != 23, "coefficient is not 23")
        for j in range(9):
            need(lemma54_residual(j) == 2 ** (j + 1) * factorial(j + 1), "Lemma 5.4 residual")
        for J in range(1, 7):
            need(F(lemma54_residual(J + 1), factorial(J + 1)) == 2 ** (J + 2) * (J + 2), "R_J")
        need(lemma54_residual(2) == 48 and F(lemma54_residual(2), 2) == 24, "second route 48, 24")
        for g in (F(1, 40), F(41, 40), F(5, 2), F(3)):
            need(6 * (2 * g) ** 2 == 24 * g * g, "6 (2g)^2 = 24 g^2")
        return "2, 8, 24, 48, 24 and 1, 2, 6, 12, 6; Lemma 5.4 route j <= 8, R_J for J <= 6; 6(2g)^2 = 24 g^2"

    def schmidt_formula():
        out = []
        for a, b in ((cx(F(3, 5)), cx(0, F(4, 5))), (cx(F(4, 5)), cx(F(-3, 5))),
                     (cx(F(9, 25), F(12, 25)), cx(0, F(4, 5))), (cx(F(12, 13)), cx(F(3, 13), F(4, 13)))):
            tn, p, qq, s = schmidt_trace_norm_sample(a, b)
            need(tn == 2 * s + 2 * p * qq, "trace norm 2 sqrt(pq) + 2 pq")
            out.append(str(tn))
        return "trace norm = 2 sqrt(pq) + 2pq on 4 Gaussian-rational states: " + ", ".join(out)

    def strong_field_data():
        H = strong_field()
        L, PL, n = edge_rates(H, KET00)
        need(trace(L) == Z0 and is_zero(PL), "Tr L_e = 0 and P_e L_e = 0")
        nu, _ = verify_square_projector(n, F(1, 40))
        need(nu == F(1, 20), "nu_e = 1/20")
        jxx, _ = verify_square_projector(mscale(cx(F(1, 40)), kron(X, X)), F(1, 40))
        _, opz = verify_square_projector(Zp, 1)
        _, opj = verify_square_projector(mscale(cx(F(1, 40)), kron(X, X)), F(1, 40))
        g_full, g_bond = opj + opz, opj
        need((g_full, g_bond) == (F(41, 40), F(1, 40)), "g with and without fields")
        return f"nu_e = {nu}, ||J XX|| = {opj}, ||Z|| = {opz}, g = {g_full}, g_bond = {g_bond}"

    def missing_field():
        t = F(4, 5)
        c = build_defect_certificate(F(1, 40), 1, t)
        d = verify_defect_certificate(c)
        need(F(252, 10000) < d[0] < d[1] < F(254, 10000), "D(4/5) near 0.0253")
        wrong = check_bound(d, F(1, 20), F(1, 40), t)
        right = check_bound(d, F(1, 20), F(41, 40), t)
        need(wrong[2], "certified violation with g_bond = 1/40")
        need(right[0] and right[1], "g = 41/40 restores the bound (lower and two-sided)")
        thr = F(1, 20) * t - 24 * F(1, 40) ** 2 * t * t
        return (f"D(4/5) in [{float_free(d[0])}, {float_free(d[1], up=True)}] < nu t - 24 g_bond^2 t^2 = "
                f"{thr} = {float_free(thr)}; g = 41/40 holds")

    def raw_rate():
        H = mat([[1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]])
        rho = kron(KET0, PLUS)
        L, PL, n = edge_rates(H, rho)
        raw, _ = verify_square_projector(L, 1)
        need(raw == 2 and is_zero(n), "||L_e||_1 = 2, n_e = 0")
        for v in ([[cx(1)], [Z0]], [[Z0], [cx(1)]]):
            need(mmul(H, kron([[cx(1)], [Z0]], v)) == kron([[cx(1)], [Z0]], mmul(Zp, v)),
                 "ZZ acts as I (x) Z on |0> (x) C^2")
        t, d = F(1, 50), (F(0), F(0))
        wrong = check_bound(d, F(2), F(1), t)
        right = check_bound(d, F(0), F(1), t)
        need(wrong[2] and right[0] and right[1], "raw rate violated, Q_e rate holds")
        return f"||L_e||_1 = 2, nu_e = 0, D = 0; 2t - 24t^2 = {2 * t - 24 * t * t} > 0 at t = 1/50"

    def sharpness_probe():
        worst, at = F(0), None
        for name, J, h in (("xx_pair", F(1), F(0)), ("strong_field_pair", F(1, 40), F(1))):
            nu, g = 2 * J, J + abs(h)
            for t in (F(1, 100), F(1, 10)):
                d = verify_defect_certificate(build_defect_certificate(J, h, t))
                hi = max(d[1] - nu * t, nu * t - d[0], F(0)) / (g * g * t * t)
                if hi > worst:
                    worst, at = hi, (name, t)
        need(at == ("xx_pair", F(1, 100)), "worst case is xx_pair at t = 1/100")
        need(F(198, 100) < worst < F(198641, 100000), "needed constant below 1.98641")
        return (f"max needed constant <= {float_free(worst, up=True)} (certified upper end rounded up; "
                f"xx_pair, t = 1/100), below 2 and far below 23")

    def damped_lambda():
        _, op_h = verify_square_projector(mscale(cx(F(1, 2)), kron(X, X)), F(1, 2))
        lower = mat([[0, 1], [0, 0]])
        _, op_l = verify_square_projector(mmul(dagger(lower), lower), 1)
        _, op_z = verify_square_projector(mmul(dagger(Zp), Zp), 1)
        s_bond, s0, s1 = 2 * op_h, 2 * F(1, 4) * op_l, 2 * F(1, 5) * op_z
        lam = max(s_bond + s0, s_bond + s1)
        need(lam == F(3, 2), "Lambda* = 3/2")
        need(s_bond == 2 * op_h and s_bond == 1, "without jumps Lambda* = 1 = 2 g")
        return f"strengths bond {s_bond}, site0 {s0}, site1 {s1}: Lambda* = {lam}; no jumps: 1 = 2g"

    def soundness():
        s, u = soundness_grid()
        need(s + u == 729 * 9, "grid size")
        return f"729 x 9 grid: ranks match minors, criterion matches meet test, {s} sound, {u} unsound with witnesses"

    def quotient():
        vals = [abs(1 + F(a, 8)) + abs(F(a, 8) - 1) for a in range(-64, 65)]
        need(min(vals) == 2 and vals[64] == 2, "min 2 attained at 0")
        return "min |1 + a| + |a - 1| over a in [-8, 8] step 1/8 is 2, attained at a = 0"

    def sin_selfcheck():
        pi = ri.pi_interval(12)
        a, b = sin_interval(pi.lo / 6, pi.hi / 6)
        need(a <= F(1, 2) <= b, "sin(pi/6) contains 1/2")
        for x in (F(1, 3), F(8, 5), F(-2), F(7, 2)):
            s, c = sin_point(x), sin_point(pi.midpoint / 2 - x)
            if s[0] > 0 and c[0] > 0:
                need(s[0] ** 2 + c[0] ** 2 <= 1 + F(1, 10 ** 9) and s[1] ** 2 + c[1] ** 2 >= 1 - F(1, 10 ** 9),
                     "sin^2 + cos^2 near 1")
            vlo, vhi = verifier_sin_bounds(x, x)
            need(s[0] <= vhi and vlo <= s[1], "builder and verifier enclosures meet")
        return "sin(pi/6) contains 1/2; builder and verifier sin enclosures meet at 4 points"

    return [("fixture:family_receipt_floors", family),
            ("fixture:family_refusals_are_data", family_refusals_as_data),
            ("fixture:half_slope_window", half_slope_grid),
            ("fixture:counting_constants", counting),
            ("fixture:schmidt_trace_norm_formula", schmidt_formula),
            ("fixture:strong_field_rates_exact", strong_field_data),
            ("fixture:missing_field_certified_violation", missing_field),
            ("fixture:raw_rate_certified_violation", raw_rate),
            ("fixture:sharpness_probe_below_two", sharpness_probe),
            ("fixture:damped_pair_lambda", damped_lambda),
            ("fixture:observer_rank_criterion_grid", soundness),
            ("fixture:coupled_carrier_ranks", coupled_carrier),
            ("fixture:quotient_witness_grid", quotient),
            ("fixture:sin_enclosure_selfcheck", sin_selfcheck)]


def float_free(x, digits=6, up=False):
    """Decimal text of a Fraction without floats, rounded down (or up with `up=True`), so a
    printed enclosure is still an enclosure."""
    scaled = x * 10 ** digits
    n = -((-scaled.numerator) // scaled.denominator) if up else scaled.numerator // scaled.denominator
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // 10 ** digits}.{n % 10 ** digits:0{digits}d}"


def _refusal_cases():
    members, premises = receipt_family()
    good = certify_family(members, premises, F(1, 64))
    dcert = build_defect_certificate(F(1, 40), 1, F(4, 5))

    def forged_floor():
        verify_family(dict(good, site_floor=good["site_floor"] + F(1, 256)))

    def forged_member_row():
        rows = list(good["member_bounds"])
        rows[0] = (rows[0][0], rows[0][1] * 2, rows[0][2])
        verify_family(dict(good, member_bounds=rows))

    def forged_window_time():
        verify_family(dict(good, time=F(1, 32)))

    def forged_member():
        m = [dict(good["members"][0], rates=[F(1), F(4)]), good["members"][1]]
        verify_family(dict(good, members=m))

    def float_premise():
        certify_family(members, (2.0, F(1, 2), 3, 1), F(1, 64))

    def forged_defect_low():
        lo, hi = dcert["D"]
        verify_defect_certificate(dict(dcert, D=(lo, hi - F(1, 1000))))

    def forged_sin():
        verify_defect_certificate(dict(dcert, sin=(dcert["sin"][0], dcert["sin"][1] - F(1, 1000))))

    def forged_omega():
        verify_defect_certificate(dict(dcert, omega2=dcert["omega2"] + F(1, 1600)))

    def forged_sqrt():
        lo, hi = dcert["r"]
        verify_defect_certificate(dict(dcert, r=(lo, lo)))

    def negative_sqrt_upper_end():
        verify_defect_certificate(dict(dcert, r=(dcert["r"][0], F(-1000)), D=(F(0), F(0))))

    def negative_omega_upper_end():
        verify_defect_certificate(dict(dcert, omega=(dcert["omega"][0], F(-100))))

    def negative_time():
        verify_defect_certificate(dict(dcert, t=-dcert["t"]))

    def zero_defect_claim():
        verify_defect_certificate(dict(dcert, D=(F(0), F(0))))

    def forged_refusal_of_valid_family():
        verify_family(dict(good, accepted=False, poly=None, member_bounds=[],
                           refusals=[("outside_uniform_window", None)]))

    def too_many_active_edges():
        mm = [dict(good["members"][0], edges=1, sites=1, rates=[F(3)] * 5), good["members"][1]]
        verify_family(dict(good, members=mm))

    def empty_rates_accepted():
        verify_family(dict(good, members=[dict(good["members"][0], rates=[])]))

    def float_in_certificate():
        verify_defect_certificate(dict(dcert, t=0.8))

    def forged_square_projector():
        verify_square_projector(mat([[1, 0], [0, 2]]), 1)

    def non_hermitian():
        verify_square_projector(mat([[0, 1], [0, 0]]), 1)

    def forged_witness_zero_image():
        verify_unsoundness_witness([[1, 0, 0], [0, 1, 0]], [[1, -1]], [0, 0, 1])

    def forged_witness_observed():
        verify_unsoundness_witness([[1, 0, 0], [0, 1, 0]], [[1, 0]], [1, 0, 0])

    def sin_out_of_range():
        sin_point(F(5))

    def sin_low_order():
        sin_point(F(1), 2)

    def defect_time_zero():
        build_defect_certificate(F(1, 40), 1, 0)

    def field_breaks_block():
        H = strong_field()
        H[1][0] = cx(1)
        block_on_00_11(H)

    return [("refusal:forged_site_floor", forged_floor),
            ("refusal:forged_member_row", forged_member_row),
            ("refusal:time_outside_window", forged_window_time),
            ("refusal:member_breaks_rate_premise", forged_member),
            ("refusal:float_premise", float_premise),
            ("refusal:forged_defect_upper_end", forged_defect_low),
            ("refusal:forged_sin_enclosure", forged_sin),
            ("refusal:forged_omega_squared", forged_omega),
            ("refusal:forged_sqrt_pq", forged_sqrt),
            ("refusal:negative_sqrt_upper_end", negative_sqrt_upper_end),
            ("refusal:negative_omega_upper_end", negative_omega_upper_end),
            ("refusal:negative_time_in_certificate", negative_time),
            ("refusal:zero_defect_claim", zero_defect_claim),
            ("refusal:forged_refusal_of_valid_family", forged_refusal_of_valid_family),
            ("refusal:more_active_edges_than_edges", too_many_active_edges),
            ("refusal:empty_rates_in_accepted_family", empty_rates_accepted),
            ("refusal:float_in_defect_certificate", float_in_certificate),
            ("refusal:forged_square_projector", forged_square_projector),
            ("refusal:square_projector_not_hermitian", non_hermitian),
            ("refusal:witness_with_zero_image", forged_witness_zero_image),
            ("refusal:witness_seen_by_observer", forged_witness_observed),
            ("refusal:sin_argument_out_of_range", sin_out_of_range),
            ("refusal:sin_order_too_low", sin_low_order),
            ("refusal:defect_time_not_positive", defect_time_zero),
            ("refusal:hamiltonian_leaves_block", field_breaks_block)]


def run_cases():
    out = []
    for name, fn in _valid_cases():
        try:
            detail, ok = fn(), True
        except Exception as exc:  # a valid control that fails is a failure
            detail, ok = f"valid control failed: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "accept", "ok": ok, "detail": detail})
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
        print(json.dumps({"label": LABEL, "ok": good, "cases": res}, indent=1))
    else:
        for r in res:
            print(f"{'ok  ' if r['ok'] else 'FAIL'} {r['case']}: {r['detail']}")
        na = sum(r["expect"] == "accept" for r in res)
        nr = sum(r["expect"] == "refuse" for r in res)
        print(f"summary: {sum(r['ok'] for r in res)}/{len(res)} cases ok "
              f"({na} valid accepted, {nr} adversarial refused) {LABEL}: {'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
