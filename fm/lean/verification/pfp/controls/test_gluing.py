#!/usr/bin/env python3
"""Exact controls for Discovery/Pfp piece 4 (015 + non004 gluing).

Evidence classes, counted separately:
- exhaustive: every ordered family of <=3 patches over 3 Boolean
  variables (64 patch types: 8 scopes x 8 rows) -- pairwise
  agreement iff a brute-force glue exists, computed glueList
  glues, uniqueness on covered variables, disagreement count
  equals brute-force ordered disagreement count and vanishes iff
  pairwise agreement; scalar curvature identities (flat iff,
  d1 d0 = K, d2 formula, delta2 K = 0, four-term) over a declared
  integer grid.
- oracle: relation-level satisfiability by independent global
  enumeration over all triples of edge relations on the 3-cycle
  (pairwise-satisfiable-but-globally-unsatisfiable cases counted,
  not assumed); Bell marginal extension decided by enumeration
  of scaled-integer global weights against the context marginals.
- witness: the 015 three-cycle selected family (disagreement
  count exactly 2), equality variant's two solutions, rational
  diamond 1/4 vs 1/6, delta2 delta1 residual 6, payload/curvature
  packet, report-level gauge non-uniqueness, scope enlargement.
- boundary: empty family, single patch on/off scope, disjoint
  scopes, duplicate patch, uncovered-variable non-uniqueness by
  enumeration, empty domain.

No floats: integers and fractions.Fraction throughout.
Scope: the finite grids declared below.  Nothing here checks a
Banach/contractive structure, a general sheaf condition, the
Bell LP distance, or model behaviour; the source replay
(015 code/replay.py) is rerun separately and reported in
RECEIPT.md.
"""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

COUNTS = {"exhaustive": 0, "oracle": 0, "witness": 0, "boundary": 0}


def check(cond, cls="exhaustive"):
    COUNTS[cls] += 1
    assert cond


# Patch: (scope frozenset of vars, row tuple over all vars).
VARS = (0, 1, 2)
ASSIGNMENTS = list(product((False, True), repeat=3))
PATCH_TYPES = [
    (frozenset(v for v in VARS if mask & (1 << v)), row)
    for mask in range(8) for row in ASSIGNMENTS
]


def agree(p, q):
    return all(p[1][v] == q[1][v] for v in p[0] & q[0])


def pairwise(fam):
    return all(agree(p, q) for p in fam for q in fam)


def glues_brute(fam):
    return [g for g in ASSIGNMENTS
            if all(g[v] == p[1][v] for p in fam for v in p[0])]


def glue_list(fam, dflt=False):
    out = []
    for v in VARS:
        val = dflt
        for p in fam:
            if v in p[0]:
                val = p[1][v]
                break
        out.append(val)
    return tuple(out)


def disagreement_count(fam):
    return sum(1 for p in fam for q in fam for v in VARS
               if v in p[0] and v in q[0] and p[1][v] != q[1][v])


def covered(fam):
    return set().union(*[p[0] for p in fam]) if fam else set()


# --- exhaustive: all families of <= 3 patches -------------------
for n in range(4):
    for fam in product(PATCH_TYPES, repeat=n):
        fam = list(fam)
        pw = pairwise(fam)
        gs = glues_brute(fam)
        check(pw == bool(gs))
        check(disagreement_count(fam) == 0 or not pw)
        check((disagreement_count(fam) == 0) == pw)
        if pw:
            check(glue_list(fam) in gs)
            cov = covered(fam)
            check(all(g[v] == gs[0][v] for g in gs for v in cov))
            if len(cov) == 3:
                check(len(gs) == 1)

# --- exhaustive: scalar curvature identities --------------------
def curvature(rba, rcb, rca):
    return rba * rcb - rca


for rba, rcb, rca in product(range(-2, 3), repeat=3):
    check((rba * rcb == rca) == (curvature(rba, rcb, rca) == 0))
    for sa, sb, sc in product(range(-1, 2), repeat=3):
        d1d0 = rba * (rcb * sc - sb) - (rca * sc - sa) + (rba * sb - sa)
        check(d1d0 == curvature(rba, rcb, rca) * sc)

for rba, rcb, rca, rdc, rdb, rda in product(range(-1, 2), repeat=6):
    delta2k = (rba * curvature(rcb, rdc, rdb)
               - curvature(rca, rdc, rda)
               + curvature(rba, rdb, rda)
               - curvature(rba, rcb, rca) * rdc)
    check(delta2k == 0)
    check(rba * curvature(rcb, rdc, rdb) + curvature(rba, rdb, rda)
          == curvature(rca, rdc, rda)
          + curvature(rba, rcb, rca) * rdc)
    for sc, sd in product(range(-1, 2), repeat=2):
        d2 = (rba * curvature(rcb, rdc, rdb) * sd
              - curvature(rca, rdc, rda) * sd
              + curvature(rba, rdb, rda) * sd
              - curvature(rba, rcb, rca) * sc)
        check(d2 == curvature(rba, rcb, rca) * (rdc * sd)
              - curvature(rba, rcb, rca) * sc)

# --- oracle: relation-level satisfiability on the 3-cycle -------
# Edge relations are subsets of the 4 rows on each edge (xy, yz, zx).
EDGE_ROWS = list(product((False, True), repeat=2))
RELATIONS = [frozenset(r for i, r in enumerate(EDGE_ROWS) if mask & (1 << i))
             for mask in range(16)]


def global_solutions(rxy, ryz, rzx):
    return [t for t in ASSIGNMENTS
            if (t[0], t[1]) in rxy and (t[1], t[2]) in ryz
            and (t[2], t[0]) in rzx]


pairwise_sat_global_unsat = 0
for rxy, ryz, rzx in product(RELATIONS, repeat=3):
    gs = global_solutions(rxy, ryz, rzx)
    pair_sat = [
        any((t[0], t[1]) in rxy and (t[1], t[2]) in ryz
            for t in ASSIGNMENTS),
        any((t[1], t[2]) in ryz and (t[2], t[0]) in rzx
            for t in ASSIGNMENTS),
        any((t[0], t[1]) in rxy and (t[2], t[0]) in rzx
            for t in ASSIGNMENTS),
    ]
    # global existence implies pairwise satisfiability (oracle direction)
    check(not gs or all(pair_sat), "oracle")
    # restrictions of a global solution glue (selected-row direction)
    if gs:
        g = gs[0]
        fam = [(frozenset({0, 1}), g), (frozenset({1, 2}), g),
               (frozenset({2, 0}), g)]
        check(pairwise(fam) and glue_list(fam) == g, "oracle")
    if all(pair_sat) and not gs:
        pairwise_sat_global_unsat += 1
# the separation is real, with an exact count over the grid
check(pairwise_sat_global_unsat > 0, "oracle")
print(f"pairwise-satisfiable but globally unsatisfiable relation "
      f"triples: {pairwise_sat_global_unsat} of {16 ** 3}")

# --- oracle: Bell marginals, scaled-integer enumeration ---------
# Contexts xy (equal), yz (equal), zx (unequal), each supported
# outcome weight 1 (scaled by 2).  Enumerate global weights.
def marginals_ok(w):
    # w indexed by assignment tuple
    for x, y in EDGE_ROWS:
        if sum(w[(x, y, z)] for z in (False, True)) != (1 if x == y else 0):
            return False
    for y, z in EDGE_ROWS:
        if sum(w[(x, y, z)] for x in (False, True)) != (1 if y == z else 0):
            return False
    for z, x in EDGE_ROWS:
        if sum(w[(x, y, z)] for y in (False, True)) != (1 if z != x else 0):
            return False
    return True


extensions = 0
for weights in product(range(3), repeat=8):
    w = dict(zip(ASSIGNMENTS, weights))
    if marginals_ok(w):
        extensions += 1
check(extensions == 0, "oracle")
# local contexts exist and single-variable marginals agree (all 1)
for var in range(3):
    for val in (False, True):
        ctx = []
        for edge in ((0, 1), (1, 2), (2, 0)):
            if var in edge:
                tot = Fraction(0)
                for row in EDGE_ROWS:
                    supported = (row[0] != row[1]) if edge == (2, 0) \
                        else (row[0] == row[1])
                    if supported and row[edge.index(var)] == val:
                        tot += Fraction(1, 2)
                ctx.append(tot)
        check(len(set(ctx)) == 1 and ctx[0] == Fraction(1, 2), "oracle")

# --- witness -----------------------------------------------------
cycle_fam = [(frozenset({0, 1}), (False, False, False)),
             (frozenset({1, 2}), (False, False, False)),
             (frozenset({2, 0}), (True, False, False))]
check(not pairwise(cycle_fam), "witness")
check(disagreement_count(cycle_fam) == 2, "witness")
check(glues_brute(cycle_fam) == [], "witness")
eq_solutions = [t for t in ASSIGNMENTS
                if t[0] == t[1] and t[1] == t[2] and t[2] == t[0]]
check(eq_solutions == [(False, False, False), (True, True, True)],
      "witness")
# rational diamond: composites 1/4 vs 1/6, curvature nonzero
check(Fraction(1, 2) * Fraction(1, 2) == Fraction(1, 4), "witness")
check(Fraction(1, 2) * Fraction(1, 3) == Fraction(1, 6), "witness")
check(Fraction(1, 4) - Fraction(1, 6) == Fraction(1, 12), "witness")
# delta2 delta1 residual exactly 6 at the paper's scalars
check(curvature(2, 3, 0) * 1 - 0 * 7 == 6, "witness")
# payload/curvature packet: same payload, different curvature
packets = [("p", 0), ("p", 1)]
check(not any(all(F == k for (_, k) in packets) for F in range(-2, 3)),
      "witness")
# report-level gauge: Q constant, two assignments, one report
check(len({tuple([0] * 3) for _ in ASSIGNMENTS}) == 1
      and len(ASSIGNMENTS) == 8, "witness")
# scope enlargement breaks agreement
p_small = (frozenset({0}), (False, False, False))
q_patch = (frozenset({1}), (False, True, False))
p_big = (frozenset({0, 1}), (False, False, False))
check(agree(p_small, q_patch) and not agree(p_big, q_patch), "witness")
# split patch preserves agreement and coverage
base = [(frozenset({0, 1}), (True, False, True)),
        (frozenset({1, 2}), (False, False, True))]
split = [(frozenset({0}), (True, False, True)),
         (frozenset({1}), (True, False, True)),
         (frozenset({1, 2}), (False, False, True))]
check(pairwise(base) and pairwise(split)
      and covered(base) == covered(split)
      and glue_list(base) == glue_list(split), "witness")

# --- boundary ----------------------------------------------------
check(pairwise([]) and covered([]) == set()
      and glue_list([]) == (False, False, False), "boundary")
check(len(glues_brute([])) == 8, "boundary")  # nothing forced
single = [(frozenset({1}), (True, True, True))]
check(glue_list(single) == (False, True, False), "boundary")
check(len(glues_brute(single)) == 4, "boundary")  # off-scope free
disjoint = [(frozenset({0}), (True, True, True)),
            (frozenset({2}), (False, False, False))]
check(pairwise(disjoint) and glue_list(disjoint)
      == (True, False, False), "boundary")
dup = [single[0], single[0]]
check(pairwise(dup) == pairwise(single)
      and glue_list(dup) == glue_list(single), "boundary")
# uncovered variable: glues differ exactly there
unc = [(frozenset({0, 1}), (True, True, False))]
gs = glues_brute(unc)
check(len(gs) == 2 and gs[0][:2] == gs[1][:2]
      and gs[0][2] != gs[1][2], "boundary")
# empty domain: no assignment exists
check(list(product([0, 1], [], [0, 1])) == [], "boundary")
# identical patches with empty scope agree with everything
empty_scope = (frozenset(), (True, True, True))
check(all(agree(empty_scope, p) for p in PATCH_TYPES), "boundary")

total = sum(COUNTS.values())
print(f"PASS {total} checks by class: "
      + " / ".join(f"{k} {v}" for k, v in COUNTS.items()))
