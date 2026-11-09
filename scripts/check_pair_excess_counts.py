#!/usr/bin/env python3
"""Finite computation: orbit counts of two-relation excess tables (seeds 22 and 23)
and the census of deciding triple sets (seed 25).

Source: H3V7N5QF @ e38945d, paper/twentysecond/paper.md (D11),
paper/twentythird/paper.md (D14), paper/twentyfifth/paper.md (D7, ledger K10).
Reconstructed from the paper statements; no explorer code is read or copied.

Layer: performed witnessing (a bounded finite computation). Every figure printed
is labelled FINITE_COMPUTATION together with the bounds it was computed at.
Nothing here states a general criterion; in particular no rank criterion
C(n - 1, 2) is asserted. The deciding test is computed directly at each set:
"balancing every triple of F forces balancing every triple" (rank of F equals
rank of all triples over Q), with an integer witness for every set that does not
decide.

Objects.
- Seed 22. A result on n terms is an excess table e: n x n -> Z (ordered pairs,
  loops included) up to a rewriting (a permutation of the terms acting on both
  coordinates). Its weight is t = sum |e|; its round is n + t.
- Seed 23. As seed 22, with e also identified with e + dg, dg(x, y) = g(x) - g(y)
  for any g: n -> Z. Its weight is the least sum |e + dg|.
- Seed 25. With every loop and two-way sum zero, a filled triple {x, y, z}
  balances e when e(x, y) + e(y, z) + e(z, x) = 0. A set F of triples decides
  when every such e balancing F balances every triple. Reversing the orientation
  of a triple negates its sum around, so deciding depends only on the unoriented
  set; the census counts unoriented sets up to rewriting.

Conventions stated explicitly (H3V ledger 22:D11 omits the first):
- two(0) = 1: the two-term table that is zero everywhere is one result. The
  closed form 4t(t^2 + 2)/3 + [t even] t gives 0 at t = 0, so dropping the
  convention gives round 2 the count one(1) + 0 = 2 instead of 3.
- one(0) = 1, one(t) = 2 for t >= 1.
- Round r with at most two terms: [r = 0] + [r >= 1] one(r - 1) + [r >= 2] two(r - 2).

Every closed form entering a round sum (one, two for seed 22; 2t^2 + t + 1 for
seed 23) is checked by Burnside at every weight that sum uses, so the 100-round
totals do not rest on the closed forms alone.

Stdlib only, deterministic. Exit status 0 exactly when every comparison agrees.
"""
from __future__ import annotations

import argparse
import itertools
import json
import sys
from fractions import Fraction

LABEL = "FINITE_COMPUTATION"


# --------------------------------------------------------------------------
# Generic helpers
# --------------------------------------------------------------------------

def l1_points(dim: int, t: int):
    """All integer vectors of length dim with sum of absolute values exactly t."""
    if dim == 0:
        if t == 0:
            yield ()
        return
    for v in range(-t, t + 1):
        for rest in l1_points(dim - 1, t - abs(v)):
            yield (v,) + rest


def permute_table(e: tuple, n: int, p: tuple) -> tuple:
    """Rewrite an n x n table (row-major) by the permutation p: new(p x, p y) = e(x, y)."""
    out = [0] * (n * n)
    for x in range(n):
        for y in range(n):
            out[p[x] * n + p[y]] = e[x * n + y]
    return tuple(out)


def poly_mul(a: list, b: list, deg: int) -> list:
    out = [0] * (deg + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if i + j > deg:
                break
            out[i + j] += ai * bj
    return out


def cycle_lengths(p: tuple) -> list:
    seen = [False] * len(p)
    lens = []
    for i in range(len(p)):
        if not seen[i]:
            L = 0
            j = i
            while not seen[j]:
                seen[j] = True
                j = p[j]
                L += 1
            lens.append(L)
    return lens


# --------------------------------------------------------------------------
# Seed 22: excess tables up to rewriting
# --------------------------------------------------------------------------

def brute22(n: int, t: int) -> int:
    """Orbits of n x n integer tables of weight t under rewriting, by listing."""
    perms = list(itertools.permutations(range(n)))
    seen = set()
    for e in l1_points(n * n, t):
        seen.add(min(permute_table(e, n, p) for p in perms))
    return len(seen)


def burnside22(n: int, deg: int) -> list:
    """Burnside count: average over rewritings of prod over cycles of ordered pairs
    of (1 + x^L) / (1 - x^L), as a power series truncated at degree deg."""
    total = [0] * (deg + 1)
    perms = list(itertools.permutations(range(n)))
    for p in perms:
        # the permutation induced on ordered pairs
        pair_perm = tuple(p[x] * n + p[y] for x in range(n) for y in range(n))
        series = [1] + [0] * deg
        for L in cycle_lengths(pair_perm):
            # (1 + x^L)/(1 - x^L) = 1 + 2 x^L + 2 x^{2L} + ...
            factor = [0] * (deg + 1)
            factor[0] = 1
            for k in range(L, deg + 1, L):
                factor[k] = 2
            series = poly_mul(series, factor, deg)
        total = [a + b for a, b in zip(total, series)]
    if any(c % len(perms) for c in total):
        raise AssertionError("Burnside average is not integral")
    return [c // len(perms) for c in total]


def one(t: int) -> int:
    return 1 if t == 0 else 2


def two22(t: int) -> int:
    if t == 0:
        return 1  # convention two(0) = 1, stated explicitly
    num = 4 * t * (t * t + 2)
    if num % 3:
        raise AssertionError("4t(t^2+2) not divisible by 3")
    return num // 3 + (t if t % 2 == 0 else 0)


def two22_closed_form_only(t: int) -> int:
    """The closed form without the t = 0 convention (as the H3V ledger D11 reads)."""
    return 4 * t * (t * t + 2) // 3 + (t if t % 2 == 0 else 0)


def round_count(r: int, two) -> int:
    return (1 if r == 0 else 0) + (one(r - 1) if r >= 1 else 0) + (two(r - 2) if r >= 2 else 0)


# --------------------------------------------------------------------------
# Seed 23: excess tables up to rewriting and coboundaries dg
# --------------------------------------------------------------------------

def add_coboundary(e: tuple, n: int, g: tuple) -> tuple:
    return tuple(e[x * n + y] + g[x] - g[y] for x in range(n) for y in range(n))


def weight23(e: tuple, n: int, bound: int) -> int:
    """Least sum |e + dg| over g with g(0) = 0 and |g(x)| <= bound."""
    best = None
    for rest in itertools.product(range(-bound, bound + 1), repeat=n - 1):
        g = (0,) + rest
        w = sum(abs(v) for v in add_coboundary(e, n, g))
        if best is None or w < best:
            best = w
    return best


def brute23(n: int, t: int) -> int:
    """Orbits of seed-23 results on n terms with weight t, by listing.

    Every such result has a representative table of plain weight t (the minimiser),
    so it suffices to list tables of weight t whose seed-23 weight is t, and to
    join two of them when a rewriting and a coboundary carry one to the other.
    The coboundary range 2t covers every shift between two weight-t tables.
    """
    perms = list(itertools.permutations(range(n)))
    bound = 2 * t + 1
    reps = [e for e in l1_points(n * n, t) if weight23(e, n, bound) == t]
    rep_set = set(reps)
    seen = set()
    for e in reps:
        orbit = []
        for p in perms:
            pe = permute_table(e, n, p)
            for rest in itertools.product(range(-bound, bound + 1), repeat=n - 1):
                f = add_coboundary(pe, n, (0,) + rest)
                if f in rep_set:
                    orbit.append(f)
        seen.add(min(orbit))
    return len(seen)


def two23(t: int) -> int:
    return 1 if t == 0 else 2 * t * t + t + 1


# --------------------------------------------------------------------------
# Seed 25: deciding sets of triples
# --------------------------------------------------------------------------

def pair_index(n: int) -> dict:
    return {pr: i for i, pr in enumerate(itertools.combinations(range(n), 2))}


def around(n: int, tri: tuple) -> list:
    """Sum around x -> y -> z -> x on antisymmetric e, as a row over pairs x < y."""
    idx = pair_index(n)
    row = [0] * len(idx)
    x, y, z = tri
    for a, b in ((x, y), (y, z), (z, x)):
        if a < b:
            row[idx[(a, b)]] += 1
        else:
            row[idx[(b, a)]] -= 1
    return row


def rref(rows: list, ncols: int):
    m = [[Fraction(v) for v in r] for r in rows]
    pivots = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [v / pv for v in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        pivots.append(c)
        r += 1
        if r == len(m):
            break
    return m[:r], pivots


def kernel_basis(rows: list, ncols: int) -> list:
    red, pivots = rref(rows, ncols) if rows else ([], [])
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for f in free:
        v = [Fraction(0)] * ncols
        v[f] = Fraction(1)
        for i, pc in enumerate(pivots):
            v[pc] = -red[i][f]
        basis.append(v)
    return basis


def integer_scale(v: list) -> list:
    den = 1
    for q in v:
        den = den * q.denominator // _gcd(den, q.denominator)
    return [int(q * den) for q in v]


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return abs(a)


def dot(a: list, b: list) -> int:
    return sum(x * y for x, y in zip(a, b))


def decide_set(n: int, tris: tuple, all_rows: list):
    """Return (decides, witness). witness is an integer antisymmetric excess (over
    pairs x < y) balancing every triple of tris and not balancing some triple."""
    ncols = len(all_rows[0])
    rows = [around(n, t) for t in tris]
    for v in kernel_basis(rows, ncols):
        w = integer_scale(v)
        if any(dot(r, w) != 0 for r in all_rows):
            if any(dot(r, w) != 0 for r in rows):
                raise AssertionError("kernel vector does not balance the set")
            return False, w
    return True, None


def census(n: int, brute_entries: int | None):
    triples = list(itertools.combinations(range(n), 3))
    all_rows = [around(n, t) for t in triples]
    perms = list(itertools.permutations(range(n)))

    def canon(mask: int) -> int:
        best = None
        for p in perms:
            m = 0
            for i, t in enumerate(triples):
                if mask >> i & 1:
                    m |= 1 << triples.index(tuple(sorted(p[v] for v in t)))
            if best is None or m < best:
                best = m
        return best

    # balanced-triple masks of non-coboundary tables with small entries
    brute_masks = None
    if brute_entries is not None:
        brute_masks = set()
        full = (1 << len(triples)) - 1
        for w in itertools.product(range(-brute_entries, brute_entries + 1),
                                   repeat=len(all_rows[0])):
            m = 0
            for i, r in enumerate(all_rows):
                if dot(r, w) == 0:
                    m |= 1 << i
            if m != full:
                brute_masks.add(m)

    orbits = {}
    labelled = {}
    for mask in range(1 << len(triples)):
        tris = tuple(t for i, t in enumerate(triples) if mask >> i & 1)
        dec, wit = decide_set(n, tris, all_rows)
        if not dec:
            # verify the witness: balances the set, unbalances some triple
            assert all(dot(around(n, t), wit) == 0 for t in tris)
            assert any(dot(r, wit) != 0 for r in all_rows)
        if brute_masks is not None:
            brute_non_deciding = any((m & mask) == mask for m in brute_masks)
            if dec and brute_non_deciding:
                raise AssertionError(f"brute force refutes deciding set {tris}")
        size = len(tris)
        labelled.setdefault(size, [0, 0])
        labelled[size][0] += 1
        labelled[size][1] += dec
        c = canon(mask)
        if c in orbits:
            if orbits[c][1] != dec:
                raise AssertionError("deciding is not constant on an orbit")
        else:
            orbits[c] = (size, dec)
    by_size = {}
    for size, dec in orbits.values():
        by_size.setdefault(size, [0, 0])
        by_size[size][0] += 1
        by_size[size][1] += dec
    return {
        "terms": n,
        "triple_sets_up_to_writing": len(orbits),
        "orbits_by_size": {str(k): {"sets": v[0], "deciding": v[1]} for k, v in sorted(by_size.items())},
        "labelled_by_size": {str(k): {"sets": v[0], "deciding": v[1]} for k, v in sorted(labelled.items())},
        "rank_all_triples": len(rref(all_rows, len(all_rows[0]))[1]),
        "brute_force_entries": brute_entries,
    }


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------

def run_all_checks(max_t: int = 10, max_t3: int = 5, rounds: int = 100,
                   census_terms: int = 5, layer_rounds: int = 7,
                   max_t23: int = 8) -> dict:
    failures = []

    def check(cond: bool, what: str):
        if not cond:
            failures.append(what)

    # Seed 22: listing versus Burnside, n = 1, 2 up to max_t, n = 3 up to max_t3
    s22 = {}
    for n, tmax in ((1, max_t), (2, max_t), (3, max_t3)):
        bs = burnside22(n, tmax)
        br = [brute22(n, t) for t in range(tmax + 1)]
        check(bs == br, f"seed22 n={n}: Burnside {bs} != listing {br}")
        s22[n] = br
    check(s22[1] == [one(t) for t in range(max_t + 1)], "seed22 one(t) mismatch")
    check(s22[2] == [two22(t) for t in range(max_t + 1)], "seed22 two(t) mismatch")
    check(two22(0) == 1 and s22[2][0] == 1, "two(0) = 1 convention")
    check(two22_closed_form_only(0) == 0, "closed form at t = 0 is 0")
    check(round_count(2, two22) == 3, "round 2 count with two(0) = 1 is 3")
    check(round_count(2, two22_closed_form_only) == 2,
          "round 2 count without the convention is 2")
    rounds22 = [round_count(r, two22) for r in range(rounds + 1)]
    total22 = sum(rounds22)
    check(rounds22[:10] == [1, 1, 3, 6, 20, 46, 102, 182, 312, 478], "seed22 round prefix")
    # the closed forms used in the round sum, checked by Burnside at every weight summed
    if rounds >= 2:
        check(burnside22(2, rounds - 2) == [two22(t) for t in range(rounds - 1)],
              "seed22 two(t): Burnside != closed form within the rounds summed")
    if rounds >= 1:
        check(burnside22(1, rounds - 1) == [one(t) for t in range(rounds)],
              "seed22 one(t): Burnside != closed form within the rounds summed")
    if rounds == 100:
        check(total22 == 31_391_855, f"seed22 sum to 100 rounds {total22}")

    # Seed 22, every number of terms: layer counts up to layer_rounds by listing and Burnside
    layers_brute, layers_burn = [], []
    for r in range(layer_rounds + 1):
        lb = 1 if r == 0 else 0  # zero terms: the empty result at round 0
        lburn = lb
        for n in range(1, r + 1):
            lb += brute22(n, r - n)
            lburn += burnside22(n, r - n)[r - n]
        layers_brute.append(lb)
        layers_burn.append(lburn)
    check(layers_brute == layers_burn, "seed22 layer counts: listing != Burnside")
    check(layers_brute == [1, 1, 3, 7, 25, 83, 316, 1272][:layer_rounds + 1],
          f"seed22 layer counts {layers_brute}")

    # Seed 23: listing versus 2t^2 + t + 1 (two terms) and one(t) (one term)
    s23_one = [brute23(1, t) for t in range(max_t23 + 1)]
    s23_two = [brute23(2, t) for t in range(max_t23 + 1)]
    check(s23_one == [one(t) for t in range(max_t23 + 1)], "seed23 one-term mismatch")
    check(s23_two == [two23(t) for t in range(max_t23 + 1)], f"seed23 two-term {s23_two}")
    rounds23 = [round_count(r, two23) for r in range(rounds + 1)]
    total23 = sum(rounds23)
    check(rounds23[:9] == [1, 1, 3, 6, 13, 24, 39, 58, 81], "seed23 round prefix")
    # 2t^2 + t + 1 at every weight summed: Burnside over (d0, d1, S) up to exchanging
    # the loops (identity: all points of weight t; exchange: d0 = d1)
    for t in range(rounds - 1):
        pts = sum((1 if r == 0 else 2) for a in range(-t, t + 1) for b in range(-t, t + 1)
                  for r in (t - abs(a) - abs(b),) if r >= 0)
        fixed = sum(1 for d in range(-t, t + 1) for S in range(-t, t + 1)
                    if 2 * abs(d) + abs(S) == t)
        if (pts + fixed) % 2 or (pts + fixed) // 2 != two23(t):
            failures.append(f"seed23 two(t) Burnside at t={t}")
            break
    if rounds == 100:
        check(total23 == 642_248, f"seed23 sum to 100 rounds {total23}")

    # Seed 25: census of deciding triple sets
    cens = {}
    for n in range(3, census_terms + 1):
        cens[n] = census(n, 1)
    if census_terms >= 4:
        c4 = cens[4]["orbits_by_size"]
        check(all(v["deciding"] == (v["sets"] if int(k) >= 3 else 0) for k, v in c4.items()),
              "four terms: exactly the sets of three or four triples decide")
    if census_terms >= 5:
        c5 = cens[5]
        check(c5["triple_sets_up_to_writing"] == 34, "five terms: 34 sets up to writing")
        ob = c5["orbits_by_size"]
        check(all(ob[str(k)]["deciding"] == 0 for k in range(6)), "five terms: none of size <= 5 decides")
        check(ob["6"] == {"sets": 6, "deciding": 3}, f"five terms size six {ob['6']}")
        check(ob["7"] == {"sets": 4, "deciding": 3}, f"five terms size seven {ob['7']}")
        check(all(ob[str(k)]["deciding"] == ob[str(k)]["sets"] for k in (8, 9, 10)),
              "five terms: every set of 8-10 decides")
        check(c5["labelled_by_size"]["6"] == {"sets": 210, "deciding": 125},
              "five terms: 125 of 210 labelled size-six sets decide")

    return {
        "label": LABEL,
        "bounds": {
            "seed22_listing": {"terms_1_2_max_weight": max_t, "terms_3_max_weight": max_t3,
                               "layer_rounds_all_terms": layer_rounds},
            "seed23_listing": {"terms_1_2_max_weight": max_t23},
            "rounds_summed": rounds,
            "seed25_census_terms": census_terms,
            "seed25_brute_force_entries": [-1, 0, 1],
        },
        "conventions": {"one(0)": 1, "two(0)": 1,
                        "round_2_with_convention": round_count(2, two22),
                        "round_2_without_convention": round_count(2, two22_closed_form_only)},
        "seed22": {"one_term": s22[1], "two_term": s22[2], "three_term": s22[3],
                   "round_counts_prefix": rounds22[:12], "sum_rounds": total22,
                   "layer_counts_all_terms": layers_brute},
        "seed23": {"one_term": s23_one, "two_term": s23_two,
                   "round_counts_prefix": rounds23[:12], "sum_rounds": total23},
        "seed25_census": {str(k): v for k, v in cens.items()},
        "not_claimed": "no general rank criterion C(n-1,2); figures hold at the stated bounds only",
        "failures": failures,
        "checked": not failures,
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--max-t", type=int, default=10)
    ap.add_argument("--max-t3", type=int, default=5)
    ap.add_argument("--max-t23", type=int, default=8)
    ap.add_argument("--rounds", type=int, default=100)
    ap.add_argument("--census-terms", type=int, default=5)
    ap.add_argument("--layer-rounds", type=int, default=7)
    args = ap.parse_args(argv)
    summary = run_all_checks(args.max_t, args.max_t3, args.rounds, args.census_terms,
                             args.layer_rounds, args.max_t23)
    print(json.dumps(summary, indent=2, sort_keys=True))
    print(f"{LABEL}: bounds {json.dumps(summary['bounds'], sort_keys=True)}")
    print("PASS" if summary["checked"] else "FAIL: " + "; ".join(summary["failures"]))
    return 0 if summary["checked"] else 1


if __name__ == "__main__":
    sys.exit(main())
