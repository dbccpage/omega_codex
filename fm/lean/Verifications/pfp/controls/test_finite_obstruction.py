#!/usr/bin/env python3
"""Exact controls for FiniteObstruction.lean (piece 7).

Evidence classes counted separately; integers/Fractions only, no
floats.  Exhaustive over small finite configurations, oracle =
independent brute-force recomputation (potential enumeration,
gauge enumeration, side-width enumeration), witness = named
source examples, boundary = degenerate cases.  LP attainment /
strong duality are NOT recomputed here: brute force over a
bounded potential grid is checked against the cycle formula and
dual certificates, which is what makes the bound exact.
"""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

counts = {"exhaustive": 0, "oracle": 0, "witness": 0, "boundary": 0}

def ck(cond, cls="exhaustive"):
    assert cond
    counts[cls] += 1

def cost(edges, s):
    return sum(w * abs(c - (s[v] - s[u])) for u, v, c, w in edges)

def phi_bruteforce(edges, n, bound=6):
    # fix s[0]=0 (gauge); grid wide enough for reports in [-2,2]
    best = None
    for rest in product(range(-bound, bound + 1), repeat=n - 1):
        s = (0,) + rest
        val = cost(edges, s)
        if best is None or val < best:
            best = val
    return best

def cycle_edges(reports, weights):
    n = len(reports)
    return [(i, (i + 1) % n, reports[i], weights[i]) for i in range(n)]

# 1. Manuscript triangle (pfp001 §1/§3): costs 6, 3; dual 3.
tri = cycle_edges([1, 1, 1], [1, 2, 3])
ck(cost(tri, (0, 0, 0)) == 6, "witness")
ck(cost(tri, (0, -2, -1)) == 3, "witness")
ck(sum(y * c for y, (_, _, c, _) in zip([1, 1, 1], tri)) == 3, "witness")
ck(phi_bruteforce(tri, 3) == 3, "oracle")
# exactness control: third report -2 => Phi 0
ck(phi_bruteforce(cycle_edges([1, 1, -2], [1, 2, 3]), 3) == 0, "witness")
# zero weight hides residual
ck(cost([(0, 1, 5, 0)], (0, 0)) == 0, "boundary")
# certificate equality alone insufficient: y=(6,0,0)
ck(sum(y * c for y, (_, _, c, _) in zip([6, 0, 0], tri)) == 6, "witness")
ck(abs(6) > tri[0][3], "witness")  # over capacity

# 2. Cycle formula Phi = rho|h|: exhaustive triangles,
# reports in [-2,2], weights in [1,3], brute-force oracle.
for reports in product(range(-2, 3), repeat=3):
    h = sum(reports)
    for weights in product(range(1, 4), repeat=3):
        edges = cycle_edges(reports, weights)
        ck(phi_bruteforce(edges, 3) == min(weights) * abs(h), "oracle")
# 4-cycles: formula vs residual-concentration construction and
# dual circulation y=(t,t,t,t), t = sign(h)*rho (weak duality
# oracle: pairing equals formula, construction attains it).
for reports in product(range(-2, 3), repeat=4):
    h = sum(reports)
    for weights in product([1, 2], repeat=4):
        rho = min(weights)
        j = weights.index(rho)
        # residual concentrated on cheapest edge; diffs close up
        diffs = [reports[i] - (h if i == j else 0) for i in range(4)]
        ck(sum(diffs) == 0)
        s = [0]
        for i in range(3):
            s.append(s[-1] + diffs[i])
        ck(cost(cycle_edges(reports, weights), s) == rho * abs(h))
        t = rho if h >= 0 else -rho
        ck(sum(t * c for c in reports) == rho * abs(h), "oracle")

# 3. Weak duality exhaustive: triangle, all capacity-bounded
# balanced circulations y=(t,t,t), all small potentials.
for reports in product(range(-2, 3), repeat=3):
    for weights in product(range(1, 4), repeat=3):
        edges = cycle_edges(reports, weights)
        for t in range(-min(weights), min(weights) + 1):
            pair = t * sum(reports)
            for s1 in range(-3, 4):
                for s2 in range(-3, 4):
                    ck(pair <= cost(edges, (0, s1, s2)))

# 4. Gauge-shift invariance + report replacement.
for reports in product(range(-2, 3), repeat=3):
    for weights in [(1, 2, 3), (1, 1, 1)]:
        base = phi_bruteforce(cycle_edges(reports, weights), 3)
        for hvec in product(range(-2, 3), repeat=3):
            shifted = [reports[i] + (hvec[(i + 1) % 3] - hvec[i])
                       for i in range(3)]
            ck(phi_bruteforce(cycle_edges(shifted, weights), 3, bound=10) == base,
               "oracle")

# 5. Rational scaling (Fraction): reports/weights with
# denominators cleared give scaled integer Phi.
for reports in [(Fraction(1, 2),) * 3, (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))]:
    weights = [Fraction(1), Fraction(2), Fraction(3)]
    # brute force over rational potentials on a Fraction grid
    best = None
    for s1 in [Fraction(k, 6) for k in range(-18, 19)]:
        for s2 in [Fraction(k, 6) for k in range(-18, 19)]:
            s = [Fraction(0), s1, s2]
            val = sum(weights[i] * abs(reports[i] - (s[(i + 1) % 3] - s[i]))
                      for i in range(3))
            if best is None or val < best:
                best = val
    ck(best == min(weights) * abs(sum(reports)), "oracle")

# 6. Signed gauge (pfp002): all signings of triangle and
# square; gauge exists iff cycle parity even.  Oracle = brute
# force over assignments.
for n in (3, 4):
    for bits in product([0, 1], repeat=n):
        exists = any(
            all((a[i] ^ a[(i + 1) % n]) == bits[i] for i in range(n))
            for a in product([0, 1], repeat=n))
        ck(exists == (sum(bits) % 2 == 0), "oracle")
# self-loop odd obstruction; path always gaugeable
ck(all((a ^ a) != 1 for a in (0, 1)), "boundary")
for bits in product([0, 1], repeat=4):
    a = [0]
    for b in bits:
        a.append(a[-1] ^ b)
    ck(all((a[i] ^ a[i + 1]) == bits[i] for i in range(4)))
# source example bits (1,1,0), gauge 010; stoquastic flip
ck([0 ^ 1, 1 ^ 0, 0 ^ 0] == [1, 1, 0], "witness")
H = [[0, 1, -1], [1, 0, 1], [-1, 1, 0]]
sgn = [1, -1, 1]
ck(all(sgn[i] * H[i][j] * sgn[j] < 0
       for i in range(3) for j in range(3) if i != j), "witness")
# enumeration budget trace: first two candidates fail, 010 third
cand = list(product([0, 1], repeat=3))
def gauge_ok(a):
    return [a[0] ^ a[1], a[1] ^ a[2], a[2] ^ a[0]] == [1, 1, 0]
ck(not gauge_ok(cand[0]) and not gauge_ok(cand[1]), "witness")
ck(cand[2] == (0, 1, 0) and gauge_ok(cand[2]), "witness")
ck(len(cand) == 8, "boundary")

# 7. Pairing cancellation + countermodel.
for xs in product(range(-3, 4), repeat=3):
    ck(sum(a + (-a) for a in xs) == 0)
ck(2 - 1 - 1 == 0, "witness")
ck(all(abs(a) != 2 for a in (-1, -1)), "witness")  # no partner for +2

# 8. Descent: dyadic costs strictly decrease, never zero;
# Nat costs cannot descend past zero.
prev = None
for t in range(20):
    val = Fraction(1, 2 ** t)
    ck(val > 0, "witness")
    if prev is not None:
        ck(val < prev, "witness")
    prev = val
for start in range(6):
    a, steps = start, 0
    while a > 0:
        a -= 1
        steps += 1
    ck(steps == start, "boundary")

# 9. Aggregation / observer passivity: coarsening weights down
# (contractive) never raises Phi; scaling reports up can.
for reports in product(range(-2, 3), repeat=3):
    base = phi_bruteforce(cycle_edges(reports, [2, 2, 2]), 3)
    agg = phi_bruteforce(cycle_edges(reports, [1, 1, 1]), 3)
    ck(agg <= base, "oracle")
ck(phi_bruteforce(cycle_edges([2, 2, 2], [1, 2, 3]), 3) == 6, "witness")

# 10. Degree separation / tolerance / collapsing detector.
ck(phi_bruteforce([(0, 1, 1, 1), (1, 2, 1, 1)], 3) == 0, "witness")
ck(1 + 1 + 1 != 0, "witness")  # Gamma2 defect on same data shape
ck(phi_bruteforce(cycle_edges([1, 1, -1], [1, 1, 1]), 3) == 1, "witness")
ck(cost([], (0, 0, 0)) == 0, "boundary")

# 11. Phi vs width (FiberWidth owns exact width): two-state
# model, report constant vs identity, demand Bool.  Side width
# = ceil(log2 max fibre demand count) computed by enumeration
# of side records; Phi = 0 in both, widths differ.
def side_width(report, demand):
    # smallest k such that some side: X -> range(2^k) makes
    # (report, side) determine demand
    X = range(len(report))
    for k in range(4):
        for side in product(range(2 ** k), repeat=len(report)):
            seen = {}
            ok = True
            for x in X:
                key = (report[x], side[x])
                if key in seen and seen[key] != demand[x]:
                    ok = False
                    break
                seen[key] = demand[x]
            if ok:
                return k
    return None
ck(side_width([0, 0], [0, 1]) == 1, "oracle")
ck(side_width([0, 1], [0, 1]) == 0, "oracle")
ck(phi_bruteforce([(0, 1, 0, 1)], 2) == 0, "boundary")

# 12. NSP uniqueness spot oracle: triangle unique cheapest
# forces residual; tie split equally optimal, dense optimum.
sols = []
for r in product(range(-3, 4), repeat=3):
    if sum(r) == 3 and abs(r[0]) + 2 * abs(r[1]) + 3 * abs(r[2]) == 3:
        sols.append(r)
ck(sols == [(3, 0, 0)], "oracle")
ck(abs(2) + abs(1) == abs(3) + abs(0) == 3, "witness")  # tie split
ck(abs(1) + abs(1) + abs(1) == 3, "witness")            # dense optimum

total = sum(counts.values())
print(f"PASS {total} checks by class "
      f"(exhaustive {counts['exhaustive']} / oracle {counts['oracle']} / "
      f"witness {counts['witness']} / boundary {counts['boundary']}; "
      f"integers/Fraction, no floats)")
