#!/usr/bin/env python3
"""Exact finite check: a spanning-forest oracle for Phi_1 against the repository's own exact
solver code/python/src/wdp/obstruction.py:exact_quotient_l1, on seeded small weighted graphs.

Phi_1(c) = min over potentials s of D(s) = sum_e w_e |c_e - (s(v) - s(u))| for claims c on
the oriented edges (u, v) of a finite graph. TASK: that minimum. COMPARISON CLASS: all
rational potentials. COST MEASURE: the weighted L1 defect D.

Oracle (written anew from the source description). D is a sum over connected components,
so each component is minimised separately. On one component the problem is a linear
program over a totally unimodular system, so a minimum is attained at a basic solution: a
potential that agrees with the claims on the edges of some spanning tree of the component.
The oracle evaluates the zero potential first, then every spanning tree in
include-before-exclude edge order, keeping the first strict minimum, with every enumeration
step charged to a budget (default 10^6) whose exhaustion is a refusal.

What is recomputed on 150 seeded graphs (2 to 7 vertices, every pair an edge with
probability 3/5 and a random orientation, isolated vertices and several components
allowed, integer weights 1..1000, claims with denominators 1..3 and numerators -12..12):
 1. oracle value = exact_quotient_l1 value, exactly, through differential(), which runs both
    solvers and refuses a disagreement (R_ORACLE_DISAGREES);
 2. the oracle's potential attains its value, and the solver's potential attains the same
    value (both evaluated by one defect function written here);
 3. the solver's certificate is accepted by wdp.obstruction.verify_quotient_certificate, so
    its dual gives the matching lower bound inside the repository's own checker;
 4. the oracle value is at most the defect of 20 seeded random potentials per graph;
 5. additivity over components: the oracle value is the sum of its component values, and on
    every graph with two or more components the solver value equals that sum.

Refusal controls (each must be refused with its code): weight 0 and weight 1001
(R_WEIGHT_RANGE; the solver also refuses weight 0 with INVALID_INPUT); a claim on an
undeclared edge (R_UNDECLARED_EDGE); a float claim (R_NOT_EXACT); a loop edge (R_SCHEMA); a
step budget of 5 on K4 (R_BUDGET_EXCEEDED); the triangle with claims 1, 1, 1 run through
differential() with the claim on (0, 2) passed to exact_quotient_l1 changed to 2, so the
reference sees holonomy 0 and value 0 against the oracle's 1 (R_ORACLE_DISAGREES, raised by
the comparison inside the real pipeline); a solver certificate with its value increased by 1, which the
repository checker refuses (CERTIFICATE_MISMATCH, recorded as R_REFERENCE_CERT_REFUSED).

Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120, path
pfp_lab/core/obstruction.py (obstruction, _component_minimum, _spanning_trees, _extend,
_tree_potential: zero potential first, include-before-exclude trees, first strict minimum,
per-component sum, step budget) with pfp_lab/tests/test_obstruction.py
(test_phi_is_a_lower_bound_attained_by_its_potential, test_components_add). Written anew;
nothing is imported from the legacy tree. Cross-checked against this repository's
code/python/src/wdp/obstruction.py (exact_quotient_l1, verify_quotient_certificate), which
is an exact two-phase simplex over Q, a different algorithm. lean4/Computation/
TagColouring.lean was read and not used: it concerns tags, colourings and the frustration
index over two-element signs, not the rational L1 quotient.

Admissions: weights integers 1..1000; at most 7 vertices; budget 10^6 steps; the
basic-solution argument for the oracle is the standard LP vertex argument, stated, not shown
here.

A pass shows: agreement of two exact algorithms on these 150 graphs, attainment, the
repository certificate check, the sampled lower bounds, additivity, and every refusal. A pass
does not show: agreement on other graphs, any running-time statement, or anything about
the idempotent projection P_S of the source (not carried). DAG node DER-51
(lean4/WitnessedDifference/Obstruction.lean: repair quotient and weak/strong L1 duality;
matching_certificate_is_optimal is the Lean form of check 3 for supplied certificates).

AuthorityEffect: None; finite rational check.
"""
from __future__ import annotations

import json
import random
import sys
from fractions import Fraction
from pathlib import Path

LABEL = "FINITE_COMPUTATION"
SOURCE = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120"
ROOT = Path(__file__).resolve().parents[1]
SEED = 4302
GRAPHS = 150
SAMPLES = 20
DEFAULT_BUDGET = 1_000_000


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
        from wdp.obstruction import exact_quotient_l1, verify_quotient_certificate
    finally:
        sys.path.remove(src)
    return FiniteComplex, Accepted, exact_quotient_l1, verify_quotient_certificate


# ------------------------------------------------------------------ the oracle
def admit(vertices, edges, weights, claims):
    vs = list(vertices)
    require(len(set(vs)) == len(vs), "R_SCHEMA")
    require(len(set(edges)) == len(edges), "R_SCHEMA")
    for u, v in edges:
        require(u in vs and v in vs and u != v, "R_SCHEMA", str((u, v)))
    require(len(weights) == len(edges), "R_SCHEMA")
    for w in weights:
        require(type(w) is int and 1 <= w <= 1000, "R_WEIGHT_RANGE", repr(w))
    for key, val in claims.items():
        require(key in edges, "R_UNDECLARED_EDGE", str(key))
        require(type(val) in (int, Fraction), "R_NOT_EXACT", repr(val))


def defect(edges, weights, claims, s):
    return sum(w * abs(Fraction(claims.get(e, 0)) - (s[e[1]] - s[e[0]]))
               for e, w in zip(edges, weights))


def components(vertices, edges):
    parent = {v: v for v in vertices}

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for u, v in edges:
        a, b = root(u), root(v)
        if a != b:
            parent[a] = b
    groups = {}
    for v in vertices:
        groups.setdefault(root(v), []).append(v)
    return [tuple(g) for g in groups.values()]


class Budget:
    def __init__(self, steps: int) -> None:
        require(type(steps) is int and steps >= 1, "R_BUDGET")
        self.remaining = steps

    def charge(self) -> None:
        require(self.remaining > 0, "R_BUDGET_EXCEEDED")
        self.remaining -= 1


def spanning_trees(component, edges, budget):
    """Spanning trees of one component (edge index tuples), include-before-exclude order."""
    if len(component) < 2:
        return
    needed = len(component) - 1

    def extend(index, chosen, parents):
        budget.charge()
        if len(chosen) == needed:
            yield chosen
            return
        if len(chosen) + (len(edges) - index) < needed:
            return
        i, (u, v) = edges[index]

        def root(p, x):
            while p[x] != x:
                x = p[x]
            return x

        ru, rv = root(parents, u), root(parents, v)
        if ru != rv:
            joined = dict(parents)
            joined[ru] = rv
            yield from extend(index + 1, chosen + (i,), joined)
        yield from extend(index + 1, chosen, parents)

    yield from extend(0, (), {x: x for x in component})


def tree_potential(component, edges, tree, claims):
    steps = {x: [] for x in component}
    for i in tree:
        u, v = edges[i]
        c = Fraction(claims.get((u, v), 0))
        steps[u].append((v, c))
        steps[v].append((u, -c))
    pot, stack = {component[0]: Fraction(0)}, [component[0]]
    while stack:
        x = stack.pop()
        for y, d in steps[x]:
            if y not in pot:
                pot[y] = pot[x] + d
                stack.append(y)
    return pot


def oracle(vertices, edges, weights, claims, budget=DEFAULT_BUDGET):
    """(Phi_1, potential, per-component values)."""
    admit(vertices, edges, weights, claims)
    counter = Budget(budget)
    total, potential, parts = Fraction(0), {}, []
    for comp in components(vertices, edges):
        members = set(comp)
        local = [(i, e) for i, e in enumerate(edges) if e[0] in members]
        local_edges = [e for _, e in local]
        local_w = [weights[i] for i, _ in local]
        best = {x: Fraction(0) for x in comp}
        best_val = defect(local_edges, local_w, claims, best)
        for tree in spanning_trees(comp, local, counter):
            cand = tree_potential(comp, edges, tree, claims)
            val = defect(local_edges, local_w, claims, cand)
            if val < best_val:
                best, best_val = cand, val
        total += best_val
        potential.update(best)
        parts.append(best_val)
    return total, potential, parts


def compare(oracle_value, reference_value):
    require(oracle_value == reference_value, "R_ORACLE_DISAGREES",
            "%s != %s" % (oracle_value, reference_value))
    return True


def differential(reference, vertices, edges, weights, claims, reference_claims=None):
    """Oracle on `claims`, exact_quotient_l1 on `reference_claims` (default: the same claims),
    then the exact comparison. Returns (value, potential, parts, certificate)."""
    FiniteComplex, Accepted, exact_quotient_l1, _ = reference
    ref_claims = claims if reference_claims is None else reference_claims
    value, pot, parts = oracle(vertices, edges, weights, claims)
    cx = FiniteComplex(vertices=tuple(vertices), edges=tuple(edges))
    res = exact_quotient_l1(cx, [Fraction(ref_claims.get(e, 0)) for e in edges],
                            [Fraction(w) for w in weights])
    require(isinstance(res, Accepted), "R_REFERENCE_REFUSED", repr(res))
    compare(value, res.value.value)
    return value, pot, parts, res.value


# ------------------------------------------------------------------ instances
def random_graph(rng):
    n = rng.randint(2, 7)
    vertices = list(range(n))
    edges = []
    for a in range(n):
        for b in range(a + 1, n):
            if rng.random() < 0.6:
                edges.append((a, b) if rng.random() < 0.5 else (b, a))
    weights = [rng.randint(1, 1000) for _ in edges]
    claims = {e: Fraction(rng.randint(-12, 12), rng.randint(1, 3)) for e in edges}
    return vertices, edges, weights, claims


def compute():
    reference = load_reference()
    Accepted, verify = reference[1], reference[3]
    rng = random.Random(SEED)
    out = {"graphs": 0, "edges_total": 0, "multi_component": 0, "edgeless": 0,
           "value_agree": 0, "oracle_attains": 0, "reference_attains": 0,
           "reference_certificate_accepted": 0, "sampled_lower_bound": 0,
           "additive": 0, "multi_component_reference_additive": 0, "positive_value": 0}
    for _ in range(GRAPHS):
        vertices, edges, weights, claims = random_graph(rng)
        out["graphs"] += 1
        out["edges_total"] += len(edges)
        value, pot, parts, cert = differential(reference, vertices, edges, weights, claims)
        ref_pot = dict(zip(vertices, cert.potential))
        multi = len(components(vertices, edges)) > 1
        out["multi_component"] += multi
        out["edgeless"] += not edges
        out["positive_value"] += value > 0
        out["value_agree"] += value == cert.value
        out["oracle_attains"] += defect(edges, weights, claims, pot) == value
        out["reference_attains"] += defect(edges, weights, claims, ref_pot) == cert.value
        out["reference_certificate_accepted"] += isinstance(verify(cert), Accepted)
        ok = True
        for _ in range(SAMPLES):
            s = {v: Fraction(rng.randint(-15, 15), rng.randint(1, 3)) for v in vertices}
            ok = ok and value <= defect(edges, weights, claims, s)
        out["sampled_lower_bound"] += ok
        out["additive"] += sum(parts) == value
        if multi:
            out["multi_component_reference_additive"] += cert.value == sum(parts)
    return out


def refusal_controls():
    reference = load_reference()
    FiniteComplex, Accepted, exact_quotient_l1, verify = reference
    rows = []

    def attempt(name, code, fn):
        try:
            fn()
            rows.append((name, code, None))
        except Refusal as r:
            rows.append((name, code, r.code))

    v = [0, 1, 2]
    e = [(0, 1), (1, 2), (0, 2)]
    c = {(0, 1): Fraction(1), (1, 2): Fraction(1), (0, 2): Fraction(1)}
    attempt("weight_zero", "R_WEIGHT_RANGE", lambda: oracle(v, e, [0, 1, 1], c))
    attempt("weight_1001", "R_WEIGHT_RANGE", lambda: oracle(v, e, [1001, 1, 1], c))
    ref = exact_quotient_l1(FiniteComplex(vertices=(0, 1, 2), edges=tuple(e)),
                            [Fraction(1)] * 3, [Fraction(0), Fraction(1), Fraction(1)])
    rows.append(("reference_weight_zero", "INVALID_INPUT",
                 None if isinstance(ref, Accepted) else ref.code.value))
    bad = dict(c)
    bad[(2, 0)] = Fraction(1)
    attempt("undeclared_edge", "R_UNDECLARED_EDGE", lambda: oracle(v, e, [1, 1, 1], bad))
    flt = dict(c)
    flt[(0, 1)] = 1.0
    attempt("float_claim", "R_NOT_EXACT", lambda: oracle(v, e, [1, 1, 1], flt))
    attempt("loop_edge", "R_SCHEMA", lambda: oracle(v, e + [(1, 1)], [1, 1, 1, 1], c))
    k4v = [0, 1, 2, 3]
    k4e = [(a, b) for a in range(4) for b in range(a + 1, 4)]
    attempt("budget_5_on_k4", "R_BUDGET_EXCEEDED",
            lambda: oracle(k4v, k4e, [1] * 6, {x: Fraction(1) for x in k4e}, budget=5))
    shifted = dict(c)
    shifted[(0, 2)] = Fraction(2)
    attempt("reference_claim_corrupted", "R_ORACLE_DISAGREES",
            lambda: differential(reference, v, e, [1, 1, 1], c, reference_claims=shifted))
    attempt("reference_claims_equal_accepted", None,
            lambda: differential(reference, v, e, [1, 1, 1], c))
    cert = exact_quotient_l1(FiniteComplex(vertices=(0, 1, 2), edges=tuple(e)),
                             [Fraction(1)] * 3, [Fraction(1)] * 3).value
    import dataclasses
    forged = dataclasses.replace(cert, value=cert.value + 1)
    checked = verify(forged)
    rows.append(("reference_cert_value_plus_one", "R_REFERENCE_CERT_REFUSED",
                 None if isinstance(checked, Accepted) else
                 ("R_REFERENCE_CERT_REFUSED" if checked.code.value == "CERTIFICATE_MISMATCH"
                  else checked.code.value)))
    return rows


EXPECTED = {
    "graphs": GRAPHS, "value_agree": GRAPHS, "oracle_attains": GRAPHS,
    "reference_attains": GRAPHS, "reference_certificate_accepted": GRAPHS,
    "sampled_lower_bound": GRAPHS, "additive": GRAPHS, "multi_component": 29,
    "positive_value": 90, "edgeless": 13, "edges_total": 830,
    "refusals_refused": 9,
}


def run_checks(expected=EXPECTED, computed=None):
    try:
        got = dict(computed) if computed is not None else compute()
    except Refusal as r:
        return {"ok": False, "mismatches": [{"count": "compute", "got": r.code, "expected": None}],
                "label": LABEL, "source": SOURCE, "results": {}}
    mism = []
    for k, e in expected.items():
        if k != "refusals_refused" and got.get(k) != e:
            mism.append({"count": k, "got": got.get(k), "expected": e})
    if got.get("multi_component_reference_additive") != got.get("multi_component"):
        mism.append({"count": "multi_component_reference_additive",
                     "got": got.get("multi_component_reference_additive"),
                     "expected": got.get("multi_component")})
    for k in ("multi_component", "positive_value"):
        if not got.get(k):
            mism.append({"count": k, "got": got.get(k), "expected": ">= 1"})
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
