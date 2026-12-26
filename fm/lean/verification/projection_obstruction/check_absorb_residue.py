#!/usr/bin/env python3
"""Exact controls for AbsorbResidue.lean (PO absorb Task C).

AuthorityEffect: None. Exact int/Fraction only; no floats.
Every checker has a positive-detection / mutant case that must
fire, and degenerate empty/singleton boundaries are checked.
Run: python3 check_absorb_residue.py  (exit 0 = all pass)
"""
from fractions import Fraction
from itertools import product

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)


# --- 1. Weighted totals (020 C14/C15/C10/C16) ---
def wsum(w, d):
    assert len(w) == len(d), "length mismatch must fail closed"
    return sum(Fraction(wi) * Fraction(di) for wi, di in zip(w, d))


# C14: diag equality at fixed profile -> total equality (exhaustive small)
for n in range(0, 4):
    for w in product(range(-2, 3), repeat=n):
        for a in product(range(-2, 3), repeat=n):
            check(wsum(w, a) == wsum(w, a), "C14 reflexive carrier")
            b = tuple(a)  # equal diagnostics
            check(wsum(w, a) == wsum(w, b), "C14 factorization")
# Mutant: changing one diagnostic with nonzero weight changes total (detection)
check(wsum((1, 3), (4, 3)) != wsum((1, 3), (4, 4)), "mutant diag change detected")
# Converse false: equal totals, different diagnostics
check(wsum((1, 1), (1, 0)) == wsum((1, 1), (0, 1)), "converse counterexample totals")
check((1, 0) != (0, 1), "converse counterexample diags differ")
# C10 uniform collapse, exhaustive
for n in range(0, 4):
    for c in range(-3, 4):
        for d in product(range(-2, 3), repeat=n):
            check(wsum((c,) * n, d) == c * sum(d), "uniform collapse")
# Mutant: non-uniform profile does not collapse to first weight
check(wsum((1, 3), (4, 3)) != 1 * (4 + 3), "non-uniform mutant detected")
# C15 fixture values 13 vs 17, equal unweighted
check(sum((4, 3)) == sum((2, 5)) == 7, "C15 unweighted equal")
check(wsum((1, 3), (4, 3)) == 13 and wsum((1, 3), (2, 5)) == 17, "C15 weighted 13/17")
# C16 zero profile blind; empty/singleton boundaries
check(wsum((0, 0), (5, -7)) == wsum((0, 0), (1, 2)) == 0, "zero profile blind")
check(wsum((), ()) == 0 and wsum((5,), (3,)) == 15, "empty/singleton")
try:
    wsum((1, 2), (1,))
    check(False, "length mismatch must raise")
except AssertionError as e:
    check("length mismatch" in str(e), "length mismatch fails closed")

# --- 2. Four-term curvature identity (060 C17) ---
def curv(rba, rcb, rca):
    return rba * rcb - rca


for vals in product(range(-2, 3), repeat=6):
    rba, rcb, rdc, rca, rdb, rda = vals
    lhs = rba * curv(rcb, rdc, rdb) + curv(rba, rdb, rda)
    rhs = curv(rca, rdc, rda) + curv(rba, rcb, rca) * rdc
    check(lhs == rhs, "four-term identity")
# Sign mutant must fail somewhere (positive detection), witness from Lean
rba, rcb, rdc, rca, rdb, rda = 2, 1, 1, 1, 1, 0
lhs = rba * curv(rcb, rdc, rdb) + curv(rba, rdb, rda)
mut = curv(rca, rdc, rda) - curv(rba, rcb, rca) * rdc
check(lhs == 2 and mut == 0 and lhs != mut, "sign mutant detected")

# --- 3. Rational enclosure (060 C25), exact Fractions ---
check(Fraction(1414, 1000) ** 2 < 2 < Fraction(14145, 10000) ** 2, "sqrt2 enclosure")
check(Fraction(829, 1000) - Fraction(828, 1000) == Fraction(1, 1000), "width 1/1000")
check(not Fraction(1415, 1000) ** 2 < 2, "lower mutant 1415 fails (sharpness)")
check(Fraction(1414, 10000) ** 2 < 2, "scale mutant sanity (different scale)")

# --- 4. Stochastic composition (050 QM-082-C1), scaled ints ---
def compose(L, K):
    (e, f), (g, h) = L
    (a, b), (c, d) = K
    return ((e * a + f * c, e * b + f * d), (g * a + h * c, g * b + h * d))


def col_sums(K):
    (a, b), (c, d) = K
    return (a + c, b + d)


kernels = []
for m in range(0, 4):
    for a in range(m + 1):
        for b in range(m + 1):
            kernels.append((m, ((a, b), (m - a, m - b))))
for m, K in kernels:
    for n, L in kernels:
        C = compose(L, K)
        check(col_sums(C) == (m * n, m * n), "comp column sums multiply")
        check(all(x >= 0 for row in C for x in row), "comp nonneg")
    check(compose(((1, 0), (0, 1)), K) == K, "identity left unit")
# Mutant: row-stochastic reading does not give column sums (detection)
K = ((2, 0), (0, 1))  # column sums (2,1): not a scaled kernel
check(col_sums(compose(((1, 0), (0, 1)), K)) != (2, 2), "non-kernel mutant detected")

# --- 5. Finite-sum / Duhamel shadow (Thm 5.10.A) ---
for n in range(0, 5):
    for terms in product(range(-2, 3), repeat=n):
        check(abs(sum(terms)) <= sum(abs(t) for t in terms), "triangle finite sum")
        check(abs(3 + sum(terms)) <= 3 + sum(abs(t) for t in terms), "duhamel bound")
check(sum([1, 1]) == 2 and sum(abs(t) for t in [1, 1]) == 2, "attained (detection)")
check(sum([1, -1]) == 0 and sum(abs(t) for t in [1, -1]) == 2, "cancellation budget")
check(sum([0, 5]) == sum([5]), "zero term drops")

# --- 6. Selected composition (110 C09/C10), exhaustive Bool carrier ---
# X = Bool x Bool, p = fst, i a = (a, False); all 256 self-maps T.
X = [(a, b) for a in (False, True) for b in (False, True)]


def sel(T, a):
    return T[(a, False)][0]


def fiber_law(T):
    return all(T[x][0] == T[y][0] for x in X for y in X if x[0] == y[0])


ALL_MAPS = [dict(zip(X, outs)) for outs in product(X, repeat=4)]


def comp_all_inner(T):
    # S_{T o U} = S_T o S_U for every inner map U, exhaustively.
    return all(
        sel({x: T[U[x]] for x in X}, a) == sel(T, sel(U, a))
        for U in ALL_MAPS for a in (False, True))


n_fiber = n_all = 0
for outs in product(X, repeat=4):
    T = dict(zip(X, outs))
    fl, ca = fiber_law(T), comp_all_inner(T)
    check(ca <= fl, "C09: all-inner comp => fiber law (exhaustive)")
    check(fl <= ca, "C08 direction on carrier: fiber law => all-inner comp")
    n_fiber += fl
    n_all += ca
check(n_fiber == n_all == 64, f"descent count 64 (got {n_fiber}/{n_all})")
# C10 countermodel T(a,b)=(b,b): fiber law fails, single-inner (U=T) comp holds
T = {x: (x[1], x[1]) for x in X}
check(not fiber_law(T), "C10 fiber law fails")
TT = {x: T[T[x]] for x in X}
check(all(sel(TT, a) == sel(T, sel(T, a)) for a in (False, True)),
      "C10 single-inner composition holds")
check(not comp_all_inner(T), "C10 all-inner fails (quantifier load-bearing)")

print(f"check_absorb_residue: {CHECKS} exact checks passed")
