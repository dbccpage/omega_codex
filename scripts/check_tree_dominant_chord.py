#!/usr/bin/env python3
"""Exact finite check: on a connected graph with a spanning tree, chord-only repair is an
exact coboundary, and under tree-dominant weights it is a minimum weighted-L1 repair,
certified by the dual z = sum_m sgn(r_m) w_{g_m} gamma_m with zero duality gap.

Setting. G = (V, E) connected, edges oriented u -> v with u < v, (d0 p)_e = p(v) - p(u), a
spanning tree T and chords g_1..g_b (b = |E| - |V| + 1). For a claim vector c (integers),
p_T is the potential with p_T(0) = 0 that satisfies every tree claim; the fundamental cycle
gamma_m has +1 on g_m and minus the signed tree path from u_m to v_m, so that
r_m = <gamma_m, c> = c_{g_m} - (p_T(v_m) - p_T(u_m)). Chord-only repair sets
c'_{g_m} = c_{g_m} - r_m and keeps the tree claims. TASK: minimise sum_e w_e |c_e - (d0 p)_e|
over p. COMPARISON CLASS: all rational potentials p. COST MEASURE: that weighted L1 sum.
Tree-dominant weights: w_e >= sum of w_{g_m} over the chords whose cycle contains e, for
every tree edge e.

What is recomputed, for K4, K3,3, Q3, K5 and the Petersen graph, each with its breadth-first
spanning tree from vertex 0, ten seeded pseudo-random instances (claims in -9..9, chord
weights in 1..5, tree weights the dominance load plus 0..3) and one exact instance:
 1. Decoupling: the cycle-chord incidence restricted to the chords is the b x b identity.
 2. Exactness: c' = d0 p_T, so the repaired claim has zero residual on every edge.
 3. Optimality without a linear-programming solver (the standard library has none): the
    dual z is checked for d0^T z = 0 at every vertex (z is a cycle, so <z, d0 p> = 0 for
    every p), |z_e| <= w_e on every edge (the box), and <z, c> = sum_m w_{g_m} |r_m| (zero
    gap). Weak duality, sum_e w_e |x_e| >= <z, x> for |z_e| <= w_e, applied to
    x = c - d0 p then gives cost(p) >= <z, c> = cost of the chord-only repair, for every p.
 4. An independent minimum: the weighted L1 objective is minimised at a basic solution, a
    potential that is tight on the edges of some spanning tree; every spanning tree of the
    graph (subsets of |V| - 1 edges that are acyclic) is enumerated and its tight potential
    evaluated, with the zero potential first. The minimum equals the chord-only cost on
    every instance.
    Shared helpers: this enumerated minimum and the chord-only repair share
    tight_potential() and cost(), so a fault in either helper would affect both sides alike.
    A third minimum that shares neither is therefore computed:
 4b. this repository's exact solver code/python/src/wdp/obstruction.py:exact_quotient_l1 (a
    two-phase simplex over Q, no spanning trees) is run on every instance, and its value must
    equal the chord-only cost; on the non-dominant K4 it must equal the enumerated minimum 1.
 5. The hypothesis is used: on K4 with its star tree, tree weights 1, chord weights 3, chord
    claims (1, 1, 0) and tree claims 0, chord-only repair costs 6 while the enumerated
    minimum is 1, and the instance is refused as R_NOT_TREE_DOMINANT.

Refusal controls (each must be refused with its code): the non-dominant K4 instance
(R_NOT_TREE_DOMINANT); a dual with one cycle sign flipped (R_DUALITY_GAP); a dual doubled
(R_DUAL_OUT_OF_BOX); a dual changed by 1 on one tree edge (R_DUAL_NOT_CYCLE); a tree with
one edge removed (R_NOT_SPANNING_TREE); a disconnected graph (R_NOT_CONNECTED); a weight 0
(R_WEIGHT_NOT_POSITIVE); a float claim (R_NOT_EXACT).

Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120, paths
papers/pfp/publication/author_review_2026_10_23/027/paper.md (section 5.5, Theorem 7 part 1:
chord decoupling and the tree-dominant optimality statement with cost sum w_g |r_m|; the
higher-Betti graph list of section 5.6) and 027/code/replay.py
(verify_c006_k4_triangular_decoupling_and_visibility_gap). The code here is written anew; the
dual certificate is the one named in the integration plan, not a construction of the source.

A pass shows: for these five graphs, these trees and these instances, the identities 1-4b and
every refusal. A pass does not show: the statement for other graphs, trees or weights, the
partial-guard visibility gap of Theorem 7 part 2, or any behaviour of a guard or solver.

Omega counterpart: DAG node DER-64 (lean4/WitnessedDifference/MarkedGaugeTransport.lean:
rooted spanning trees, tree-edge potentials and fundamental-cycle holonomy); related,
not instantiated: DER-47 (RootGaugeNormalization on complete tables) and DER-51
(dual_certificate_lower_bound, the weak-duality step in Lean for supplied certificates).

AuthorityEffect: None; finite rational check.
"""
from __future__ import annotations

import itertools
import json
import random
import sys
from fractions import Fraction
from pathlib import Path

LABEL = "FINITE_COMPUTATION"
SOURCE = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120"
ROOT = Path(__file__).resolve().parents[1]
SEED = 20261111
TRIALS = 10


class Refusal(Exception):
    def __init__(self, code: str, detail: str = "") -> None:
        Exception.__init__(self, code + (": " + detail if detail else ""))
        self.code = code


def require(cond: bool, code: str, detail: str = "") -> None:
    if not cond:
        raise Refusal(code, detail)


def load_reference():
    src = str(ROOT / "code/python/src")
    sys.path.insert(0, src)
    try:
        from wdp.cochains import FiniteComplex
        from wdp.core import Accepted
        from wdp.obstruction import exact_quotient_l1
    finally:
        sys.path.remove(src)
    return FiniteComplex, Accepted, exact_quotient_l1


def reference_minimum(reference, n, edges, w, c):
    """Value of exact_quotient_l1 (independent of tight_potential and cost)."""
    FiniteComplex, Accepted, exact_quotient_l1 = reference
    res = exact_quotient_l1(FiniteComplex(vertices=tuple(range(n)), edges=tuple(edges)),
                            [Fraction(x) for x in c], [Fraction(x) for x in w])
    require(isinstance(res, Accepted), "R_REFERENCE_REFUSED", repr(res))
    return res.value.value


def exact(v) -> Fraction:
    require(type(v) in (int, Fraction), "R_NOT_EXACT", repr(v))
    return Fraction(v)


# ------------------------------------------------------------------ graphs
def complete(n):
    return n, list(itertools.combinations(range(n), 2))


def k33():
    return 6, [(a, b) for a in range(3) for b in range(3, 6)]


def q3():
    return 8, sorted((a, a ^ (1 << k)) for a in range(8) for k in range(3) if a < a ^ (1 << k))


def petersen():
    edges = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + \
            [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return 10, sorted(tuple(sorted(e)) for e in edges)


GRAPHS = {"K4": complete(4), "K33": k33(), "Q3": q3(), "K5": complete(5), "Petersen": petersen()}


def adjacency(n, edges):
    adj = {v: [] for v in range(n)}
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    for v in adj:
        adj[v].sort()
    return adj


def bfs_tree(n, edges):
    adj = adjacency(n, edges)
    seen, order, tree = {0}, [0], []
    for x in order:
        for y, i in adj[x]:
            if y not in seen:
                seen.add(y)
                order.append(y)
                tree.append(i)
    require(len(seen) == n, "R_NOT_CONNECTED")
    return sorted(tree)


def admit(n, edges, tree):
    require(len(set(edges)) == len(edges) and all(0 <= u < v < n for u, v in edges), "R_SCHEMA")
    # connected
    adj = adjacency(n, edges)
    seen, stack = {0}, [0]
    while stack:
        x = stack.pop()
        for y, _ in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    require(len(seen) == n, "R_NOT_CONNECTED")
    require(len(tree) == n - 1 and len(set(tree)) == n - 1 and acyclic(n, [edges[i] for i in tree]),
            "R_NOT_SPANNING_TREE")


def acyclic(n, es) -> bool:
    parent = list(range(n))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u, v in es:
        a, b = root(u), root(v)
        if a == b:
            return False
        parent[a] = b
    return True


def tight_potential(n, edges, tree, c):
    """Potential with p(0) = 0 that satisfies the claims on every listed tree edge."""
    adj = {v: [] for v in range(n)}
    for i in tree:
        u, v = edges[i]
        adj[u].append((v, c[i]))
        adj[v].append((u, -c[i]))
    p, stack = {0: Fraction(0)}, [0]
    while stack:
        x = stack.pop()
        for y, d in adj[x]:
            if y not in p:
                p[y] = p[x] + d
                stack.append(y)
    return [p[v] for v in range(n)]


def tree_path(n, edges, tree, a, b):
    """Signed tree edges on the path a -> b: list of (edge index, +1 along orientation)."""
    adj = {v: [] for v in range(n)}
    for i in tree:
        u, v = edges[i]
        adj[u].append((v, i, 1))
        adj[v].append((u, i, -1))
    prev, stack = {a: None}, [a]
    while stack:
        x = stack.pop()
        for y, i, s in adj[x]:
            if y not in prev:
                prev[y] = (x, i, s)
                stack.append(y)
    path, x = [], b
    while prev[x] is not None:
        px, i, s = prev[x]
        path.append((i, s))
        x = px
    return path[::-1]


def cycles(n, edges, tree):
    chords = [i for i in range(len(edges)) if i not in set(tree)]
    out = []
    for g in chords:
        u, v = edges[g]
        gam = [0] * len(edges)
        gam[g] = 1
        for i, s in tree_path(n, edges, tree, u, v):
            gam[i] -= s
        out.append(gam)
    return chords, out


def cost(w, c, edges, p):
    return sum(w[i] * abs(c[i] - (p[v] - p[u])) for i, (u, v) in enumerate(edges))


def divergence(n, edges, z):
    div = [Fraction(0)] * n
    for i, (u, v) in enumerate(edges):
        div[v] += z[i]
        div[u] -= z[i]
    return div


def check_dual(n, edges, w, c, z, value):
    require(all(x == 0 for x in divergence(n, edges, z)), "R_DUAL_NOT_CYCLE")
    require(all(abs(z[i]) <= w[i] for i in range(len(edges))), "R_DUAL_OUT_OF_BOX")
    require(sum(z[i] * c[i] for i in range(len(edges))) == value, "R_DUALITY_GAP")
    return True


def sgn(x) -> int:
    return (x > 0) - (x < 0)


def chord_repair(n, edges, tree, w, c, dual=None):
    """Return the certificate of the chord-only repair, refusing non-dominant weights."""
    admit(n, edges, tree)
    w = [exact(x) for x in w]
    c = [exact(x) for x in c]
    require(len(w) == len(edges) == len(c), "R_SCHEMA")
    require(all(x > 0 for x in w), "R_WEIGHT_NOT_POSITIVE")
    chords, gams = cycles(n, edges, tree)
    incidence = [[gam[g] for g in chords] for gam in gams]
    identity = all(incidence[a][b] == (1 if a == b else 0)
                   for a in range(len(chords)) for b in range(len(chords)))
    for i in tree:
        load = sum(w[g] for g, gam in zip(chords, gams) if gam[i] != 0)
        require(w[i] >= load, "R_NOT_TREE_DOMINANT", "edge %s: %s < %s" % (edges[i], w[i], load))
    p = tight_potential(n, edges, tree, c)
    r = [sum(gam[i] * c[i] for i in range(len(edges))) for gam in gams]
    repaired = list(c)
    for g, rm in zip(chords, r):
        repaired[g] = c[g] - rm
    exact_ok = all(repaired[i] == p[v] - p[u] for i, (u, v) in enumerate(edges))
    value = sum(w[g] * abs(rm) for g, rm in zip(chords, r))
    require(value == cost(w, c, edges, p), "R_INTERNAL")
    z = dual
    if z is None:
        z = [Fraction(0)] * len(edges)
        for g, gam, rm in zip(chords, gams, r):
            for i in range(len(edges)):
                z[i] += sgn(rm) * w[g] * gam[i]
    check_dual(n, edges, w, c, z, value)
    return {"value": value, "decoupling_identity": identity, "repair_exact": exact_ok,
            "residuals": r, "dual": z}


def enumerated_minimum(n, edges, w, c):
    """Minimum over the zero potential and every spanning-tree tight potential."""
    c = [Fraction(x) for x in c]
    best = cost(w, c, edges, [Fraction(0)] * n)
    trees = 0
    for sub in itertools.combinations(range(len(edges)), n - 1):
        if not acyclic(n, [edges[i] for i in sub]):
            continue
        trees += 1
        v = cost(w, c, edges, tight_potential(n, edges, list(sub), c))
        if v < best:
            best = v
    return best, trees


def instances():
    rng = random.Random(SEED)
    out = []
    for name, (n, edges) in GRAPHS.items():
        tree = bfs_tree(n, edges)
        chords, gams = cycles(n, edges, tree)
        for t in range(TRIALS + 1):
            w = [0] * len(edges)
            for g in chords:
                w[g] = rng.randint(1, 5)
            for i in tree:
                w[i] = sum(w[g] for g, gam in zip(chords, gams) if gam[i] != 0) + rng.randint(0, 3)
            if t < TRIALS:
                c = [rng.randint(-9, 9) for _ in edges]
            else:
                p = [rng.randint(-9, 9) for _ in range(n)]
                c = [p[v] - p[u] for u, v in edges]
            out.append((name, t, n, edges, tree, w, c))
    return out


def nondominant_k4():
    n, edges = complete(4)
    tree = [0, 1, 2]                      # (0,1), (0,2), (0,3): the star at 0
    w = [1, 1, 1, 3, 3, 3]
    c = [0, 0, 0, 1, 1, 0]                # chords (1,2), (1,3), (2,3)
    return n, edges, tree, w, c


def compute():
    reference = load_reference()
    rows = {}
    for name, t, n, edges, tree, w, c in instances():
        cert = chord_repair(n, edges, tree, w, c)
        best, trees = enumerated_minimum(n, edges, w, c)
        row = rows.setdefault(name, {"vertices": n, "edges": len(edges),
                                     "b1": len(edges) - n + 1, "spanning_trees": trees,
                                     "instances": 0, "agree": 0, "reference_agree": 0,
                                     "decoupling": 0, "exact": 0, "zero_value_instances": 0})
        row["instances"] += 1
        row["agree"] += cert["value"] == best
        row["reference_agree"] += cert["value"] == reference_minimum(reference, n, edges, w, c)
        row["decoupling"] += cert["decoupling_identity"]
        row["exact"] += cert["repair_exact"]
        row["zero_value_instances"] += cert["value"] == 0
    n, edges, tree, w, c = nondominant_k4()
    p = tight_potential(n, edges, tree, [Fraction(x) for x in c])
    nd = {"chord_only_cost": int(cost(w, c, edges, p)),
          "enumerated_minimum": int(enumerated_minimum(n, edges, w, c)[0]),
          "reference_minimum": int(reference_minimum(reference, n, edges, w, c))}
    return {"graphs": rows, "nondominant_k4": nd}


def refusal_controls():
    rows = []

    def attempt(name, code, fn):
        try:
            fn()
            rows.append((name, code, None))
        except Refusal as r:
            rows.append((name, code, r.code))

    n, edges, tree, w, c = nondominant_k4()
    attempt("nondominant_k4", "R_NOT_TREE_DOMINANT", lambda: chord_repair(n, edges, tree, w, c))
    name, t, n, edges, tree, w, c = instances()[0]
    cert = chord_repair(n, edges, tree, w, c)
    chords, gams = cycles(n, edges, tree)
    m = next(k for k, rm in enumerate(cert["residuals"]) if rm != 0)
    flipped = [cert["dual"][i] - 2 * sgn(cert["residuals"][m]) * w[chords[m]] * gams[m][i]
               for i in range(len(edges))]
    attempt("dual_one_sign_flipped", "R_DUALITY_GAP",
            lambda: chord_repair(n, edges, tree, w, c, dual=flipped))
    attempt("dual_doubled", "R_DUAL_OUT_OF_BOX",
            lambda: chord_repair(n, edges, tree, w, c, dual=[2 * x for x in cert["dual"]]))
    bumped = list(cert["dual"])
    bumped[tree[0]] += 1
    attempt("dual_bumped_on_tree_edge", "R_DUAL_NOT_CYCLE",
            lambda: chord_repair(n, edges, tree, w, c, dual=bumped))
    attempt("tree_missing_edge", "R_NOT_SPANNING_TREE",
            lambda: chord_repair(n, edges, tree[1:], w, c))
    attempt("disconnected_graph", "R_NOT_CONNECTED",
            lambda: chord_repair(5, edges, tree, w, c))
    w0 = list(w)
    w0[chords[0]] = 0
    attempt("zero_weight", "R_WEIGHT_NOT_POSITIVE", lambda: chord_repair(n, edges, tree, w0, c))
    cf = list(c)
    cf[0] = 0.5
    attempt("float_claim", "R_NOT_EXACT", lambda: chord_repair(n, edges, tree, w, cf))
    attempt("valid_instance_accepted", None, lambda: chord_repair(n, edges, tree, w, c))
    return rows


EXPECTED = {
    "graphs": {
        "K4": {"vertices": 4, "edges": 6, "b1": 3, "spanning_trees": 16},
        "K33": {"vertices": 6, "edges": 9, "b1": 4, "spanning_trees": 81},
        "Q3": {"vertices": 8, "edges": 12, "b1": 5, "spanning_trees": 384},
        "K5": {"vertices": 5, "edges": 10, "b1": 6, "spanning_trees": 125},
        "Petersen": {"vertices": 10, "edges": 15, "b1": 6, "spanning_trees": 2000},
    },
    "per_graph": {"instances": TRIALS + 1, "agree": TRIALS + 1, "reference_agree": TRIALS + 1,
                  "decoupling": TRIALS + 1, "exact": TRIALS + 1},
    "nondominant_k4": {"chord_only_cost": 6, "enumerated_minimum": 1, "reference_minimum": 1},
    "refusals_refused": 8,
}


def run_checks(expected=EXPECTED):
    got = compute()
    mism = []
    for g, e in expected["graphs"].items():
        row = got["graphs"].get(g, {})
        for k, v in list(e.items()) + list(expected["per_graph"].items()):
            if row.get(k) != v:
                mism.append({"count": "%s.%s" % (g, k), "got": row.get(k), "expected": v})
        if row.get("zero_value_instances", 0) < 1:
            mism.append({"count": "%s.zero_value_instances" % g, "got": row.get("zero_value_instances"),
                         "expected": ">= 1"})
    if got["nondominant_k4"] != expected["nondominant_k4"]:
        mism.append({"count": "nondominant_k4", "got": got["nondominant_k4"],
                     "expected": expected["nondominant_k4"]})
    rows = refusal_controls()
    refused = 0
    for name, code, raised in rows:
        if raised != code:
            mism.append({"count": "refusal:" + name, "got": raised, "expected": code})
        elif code is not None:
            refused += 1
    if refused != expected["refusals_refused"]:
        mism.append({"count": "refusals_refused", "got": refused, "expected": expected["refusals_refused"]})
    got["refusals"] = [{"name": n, "expected": c, "raised": r} for n, c, r in rows]
    return {"ok": not mism, "mismatches": mism, "label": LABEL, "source": SOURCE, "seed": SEED,
            "results": got}


def main(argv=None):
    r = run_checks()
    print(json.dumps(r, sort_keys=True))
    print("PASS" if r["ok"] else "FAIL")
    return 0 if r["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
