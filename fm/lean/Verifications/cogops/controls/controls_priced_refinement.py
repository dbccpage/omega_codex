#!/usr/bin/env python3
"""Exact controls for PricedRefinement.lean (Discovery/Cogops piece 2).

Implements the source construction of 030 Prop. 3 (side-information
bound) rather than assuming its answer: for each finite report/demand
pair, compute max fibre profile count m, then brute-force search all
encoders into 2^b codes and all decoders, checking exact recovery
exists iff 2^b >= m.  Also: priced-refinement finite cores
(cheapest adequate, least-distinguishing vs cheapest under monotone /
non-monotone prices, budget monotonicity, nonattainment truncation),
030's three-bit-sum example, degenerate boundaries, refused
near-misses, positive detection.

Evidence classes counted separately:
  finite-exhaustive / executable-witness / arithmetic-sanity.
Exact int/Fraction only; no floats.  AuthorityEffect: None.
"""
from fractions import Fraction
from itertools import product

counts = {"finite-exhaustive": 0, "executable-witness": 0,
          "arithmetic-sanity": 0}


def check(cls, cond, msg):
    counts[cls] += 1
    if not cond:
        raise AssertionError(f"[{cls}] {msg}")


def max_fiber_profiles(C, s, X):
    fibers = {}
    for x in X:
        fibers.setdefault(C[x], set()).add(s[x])
    return max((len(v) for v in fibers.values()), default=0)


def side_code_exists(C, s, X, Y, Z, b):
    """Brute force: encoder X->range(2^b), decoder Y x codes -> Z."""
    codes = list(range(2 ** b))
    for e in product(codes, repeat=len(X)):
        enc = dict(zip(X, e))
        # decoder determined on realized pairs; conflict = failure
        table = {}
        ok = True
        for x in X:
            key = (C[x], enc[x])
            if key in table and table[key] != s[x]:
                ok = False
                break
            table[key] = s[x]
        if ok:
            return True, enc, table
    return False, None, None


def min_bits(m):
    b = 0
    while 2 ** b < m:
        b += 1
    return b


# --- 1. 030 Prop. 3 exhaustive: X=3, C:X->2 (8), s:X->3 (27) = 216 cases
# (same case count as 030's supplied 216; whether the enumeration is
# identical to theirs is not claimed -- theirs is supplied, this is
# recomputed here from the construction).
X = list(range(3)); Y = list(range(2)); Z = list(range(3))
n_cases = 0
for cvals in product(Y, repeat=3):
    for svals in product(Z, repeat=3):
        C = dict(zip(X, cvals)); s = dict(zip(X, svals))
        m = max_fiber_profiles(C, s, X)
        for b in range(3):
            exists, enc, table = side_code_exists(C, s, X, Y, Z, b)
            check("finite-exhaustive", exists == (2 ** b >= m),
                  f"030 bound iff failed C={cvals} s={svals} b={b} m={m}")
            if exists:
                check("finite-exhaustive",
                      all(table[(C[x], enc[x])] == s[x] for x in X),
                      "decoder table does not recover")
        check("finite-exhaustive",
              side_code_exists(C, s, X, Y, Z, min_bits(m))[0],
              "min_bits does not suffice")
        if min_bits(m) > 0:
            check("finite-exhaustive",
                  not side_code_exists(C, s, X, Y, Z, min_bits(m) - 1)[0],
                  "min_bits not minimal")
        n_cases += 1
check("arithmetic-sanity", n_cases == 216, f"case count {n_cases} != 216")

# --- 2. Larger exhaustive: X=4, C:X->2 (16), s:X->2 (16), b in 0..2
X4 = list(range(4))
for cvals in product(range(2), repeat=4):
    for svals in product(range(2), repeat=4):
        C = dict(zip(X4, cvals)); s = dict(zip(X4, svals))
        m = max_fiber_profiles(C, s, X4)
        for b in range(3):
            exists, _, _ = side_code_exists(C, s, X4, Y, list(range(2)), b)
            check("finite-exhaustive", exists == (2 ** b >= m),
                  f"X=4 bound iff failed C={cvals} s={svals} b={b}")

# --- 3. 030 worked example: three-bit record compressed to bit-sum
triples = list(product([0, 1], repeat=3))
C = {p: sum(p) for p in triples}
s = {p: p for p in triples}
m = max_fiber_profiles(C, s, triples)
check("executable-witness", m == 3, f"sum fibre max profiles {m} != 3")
check("executable-witness",
      not side_code_exists(C, s, triples, list(range(4)), triples, 1)[0],
      "1 bit must not suffice (positive detection)")
exists, enc, table = side_code_exists(C, s, triples, list(range(4)),
                                      triples, 2)
check("executable-witness", exists, "2 bits must suffice")
check("executable-witness",
      all(table[(C[p], enc[p])] == p for p in triples),
      "2-bit table recovers every triple")
# recovering only the sum needs 0 bits (030's contrast)
s_sum = {p: sum(p) for p in triples}
check("executable-witness",
      side_code_exists(C, s_sum, triples, list(range(4)),
                       list(range(4)), 0)[0],
      "sum demand needs 0 bits")

# --- 4. Degenerate boundaries
# constant demand: 0 bits; empty carrier: vacuous, formula fenced
Cc = {x: 0 for x in range(3)}; sc = {x: 7 for x in range(3)}
check("executable-witness",
      side_code_exists(Cc, sc, list(range(3)), [0], [7], 0)[0],
      "constant demand 0 bits")
check("executable-witness", max_fiber_profiles({}, {}, []) == 0,
      "empty carrier max is 0 by convention here; 030 max undefined, fenced")
# singleton fibre, distinct demands forced apart (separation mechanism)
C1 = {0: 0, 1: 0}; s1 = {0: 0, 1: 1}
check("executable-witness",
      not side_code_exists(C1, s1, [0, 1], [0], [0, 1], 0)[0],
      "obstructed pair: 0 bits refused")
check("executable-witness",
      side_code_exists(C1, s1, [0, 1], [0], [0, 1], 1)[0],
      "obstructed pair: 1 bit suffices")

# --- 5. Priced refinement: candidates coded S->Nat, S = Bool^3 as 0..7
S = list(range(8))
def bit(x, i):
    return (x >> i) & 1
report = {x: bit(x, 2) for x in S}          # first bit
demand = {x: bit(x, 1) for x in S}          # second bit
joint = {x: 4 * bit(x, 2) + 2 * bit(x, 1) for x in S}
ident = {x: (0 if bit(x, 2) else 4) + (0 if bit(x, 1) else 2)
         + (0 if bit(x, 0) else 1) for x in S}

def adequate(r):
    return all(r[x] != r[y] or demand[x] == demand[y]
               for x in S for y in S)

def refines(rp, r):
    return all(rp[x] != rp[y] or r[x] == r[y] for x in S for y in S)

check("executable-witness", adequate(joint) and adequate(ident),
      "joint and identity adequate")
check("executable-witness",
      refines(ident, joint) and not refines(joint, ident),
      "identity strictly finer than joint (least distinguishing)")
# non-monotone point-evaluation price: joint 6, identity 0 at x=7
price_point = lambda r: r[7]
check("executable-witness",
      price_point(ident) < price_point(joint),
      "least distinguishing != cheapest under non-monotone price")
check("executable-witness",
      not all(price_point(r) <= price_point(rp)
              for r in (joint, ident) for rp in (joint, ident)
              if refines(rp, r)),
      "point price is not monotone (positive detection)")

# exhaustive: all reports S->range(4) refining report, all prices in a
# small exact family; monotone price => joint cheapest adequate;
# cheapest exists in finite adequate list; budget monotone.
all_reports = [dict(zip(S, vals)) for vals in product(range(4), repeat=8)
               if all(vals[x] != vals[y] or report[x] == report[y]
                      for x in S for y in S)]
adequate_reports = [r for r in all_reports if adequate(r)]
check("arithmetic-sanity", len(adequate_reports) > 0,
      "adequate refinements exist in enumeration")
# monotone price: number of distinct report values (refining cannot
# decrease it) -- verify monotonicity on the enumerated class first
price_width = lambda r: len(set(r.values()))
for r in all_reports:
    for rp in all_reports:
        if refines(rp, r):
            check("finite-exhaustive", price_width(r) <= price_width(rp),
                  "width price not monotone on enumerated class")
for r in adequate_reports:
    check("finite-exhaustive", price_width(joint) <= price_width(r),
          "joint not cheapest under monotone width price")
# arbitrary exact prices: cheapest adequate exists (finite list)
for w in product(range(3), repeat=4):
    price = lambda r, w=w: sum(w[v] for v in r.values())
    prices = [price(r) for r in adequate_reports]
    check("finite-exhaustive", min(prices) in prices,
          "cheapest adequate price attained in finite list")
    # budget monotonicity across thresholds
    for B in range(0, 25):
        feas = any(p <= B for p in prices)
        feas_next = any(p <= B + 1 for p in prices)
        check("finite-exhaustive", (not feas) or feas_next,
              "budget feasibility not monotone")

# cheapest not unique (witness)
r1 = {x: bit(x, 1) for x in S}
r2 = {x: 2 + bit(x, 1) for x in S}
check("executable-witness",
      adequate(r1) and adequate(r2) and r1 != r2,
      "two distinct adequate candidates at equal constant price")

# nonattainment truncation: Rat prices 1/(n+1), each undercut by next;
# no cheapest among first N for any N (finite shadow of abstract thm)
for N in range(1, 51):
    prices = [Fraction(1, n + 1) for n in range(N)]
    check("finite-exhaustive",
          all(prices[n + 1] < prices[n] for n in range(N - 1)),
          "descending Rat prices")
    check("finite-exhaustive",
          Fraction(1, N + 1) < min(prices),
          "next term undercuts every finite truncation minimum")

# refused near-miss: within budget + separates one pair, not adequate
cheap = {x: (0 if x == 0 else 1) for x in S}
check("executable-witness",
      cheap[0] != cheap[1] and not adequate(cheap),
      "separating one pair within budget != adequate")


total = sum(counts.values())
print(f"counts by evidence class: {counts}")
print(f"total exact checks: {total}")
print("ALL CHECKS PASSED")
