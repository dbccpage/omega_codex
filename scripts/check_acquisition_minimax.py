#!/usr/bin/env python3
"""Exact finite check: the adaptive witness-acquisition minimax V(K, T), its explicit
no-solution result, the fixed-suite cost, and the fiber criterion for policies.

What is recomputed. A fixture lists models (at most 12), the actions each model permits,
and deterministic tests (at most 10), each with a positive integer cost and a total outcome
table. TASK "action": reach a residual family with a common permitted action; TASK
"identity": reach a residual family of one model. COMPARISON CLASS: adaptive policy trees
that never repeat a test along a path (adaptive), or test subsets paid in full (fixed).
COST MEASURE: worst case over the models of the summed prices of the tests on the path
(adaptive), or the summed prices of the subset (fixed). No prior over models is used.

 1. The recurrence of the source: V(K, T) = 0 if K is terminal, otherwise the minimum over
    informative t in T of c(t) + max over the nonempty outcomes o of V(K_{t,o}, T \\ {t}).
    An empty minimum is NO_SOLUTION, an explicit result, never a large number. Written
    here anew (memoised over (K, T)); the source's lexicographic tie-break by test name is
    kept so the policy tree is deterministic.
 2. An independent brute force: every non-repeating adaptive tree over the fixture's tests,
    uninformative tests included, enumerated explicitly and evaluated leaf by leaf. Its
    minimum is compared with the recurrence on every instance of two censuses. Census A:
    3 models, every assignment of action sets from the subsets of {a, b} (64), every pair of
    binary outcome columns for two tests (64), price pairs (1,1), (1,10), (3,2), both targets
    (24576 instances, 196608 trees). Census B: 4 models 00..11 with singleton actions, every
    ordered triple of binary outcome columns for three tests priced 1, 2, 3 (4096 instances,
    488704 trees).
    Shared helpers: the brute force and the recurrence share validate(), split() (the
    residual partition by outcome), terminal() and common() (the stopping rule), and the
    fixed-suite search shares terminal(). A fault in one of these helpers would affect both
    sides alike and would not show as a disagreement; the cross-check covers the recursion,
    the memoisation, the max/min structure and the tie-break, not these helpers. The fixture
    values in item 7 and the replay in item 8 are the checks on them that do not go through
    the recursion.
 3. The full-signature certificate: models with equal outcomes on every test form a class;
    the recurrence returns NO_SOLUTION exactly when some class is not terminal, on every
    census instance.
 4. The fixed-suite cost by exhaustive subsets, with adaptive <= fixed on every census
    instance (NO_SOLUTION for one exactly when for the other), and the count of instances
    where adaptive is strictly cheaper.
 5. The fiber criterion: a total policy on two report labels into actions {0, 1} exists iff
    every report fiber has a common action, against brute-force policy enumeration on all
    585 cases (0..3 presentations, 2 labels, every action subset including the empty one).
 6. The two-model closed form: 9 nonempty action assignments times 16 two-test tables with
    prices 2 and 5; V is 0 if the action sets meet, else the cheapest separating price, else
    NO_SOLUTION.
 7. Fixtures: three-way-v1 (m1..m3 permit {a,b}, {b,c}, {a,c}; t1 cost 1 outcomes (0,1,1),
    t2 cost 10 outcomes (0,0,1)): adaptive and fixed action cost 1, identity cost 11, the
    only conflict hyperedge {m1, m2, m3}. Four models 00..11 with singleton actions and unit
    tests root/left/right: adaptive 2, best fixed suite 3.
 8. A policy-tree replay that does not call the solver: exact residuals at every node, no
    repeated test, informative tests only, every outcome branch present, leaf action common
    to the residual, recomputed worst cost equal to the reported cost.

Refusal controls (each must be refused with its code): cost 0, -1, True, 1.5
(R_COST_NOT_POSITIVE); a partial outcome table (R_OUTCOME_TABLE); 13 models (R_MODELS); 11
tests (R_TOO_MANY_TESTS); an action table missing a model (R_ACTION_TABLE); tampered policy
trees: wrong residual (R_TREE_RESIDUAL), dropped branch (R_TREE_BRANCHES), leaf action not
common (R_TREE_LEAF), understated cost (R_TREE_COST), repeated test (R_TREE_REPEAT), a
constant test inserted at the root of the identity tree with its cost added
(R_TREE_BRANCHES, the "informative tests only" rule); an
impossibility certificate whose members are separated by a test (R_CERTIFICATE).

Source: CW at revision 15df75f8c153e30a7f5902447fef7e310ed10b2d, paths
documentation/programme/research_core.md (sections 3 to 5, lines 60-140), witnessed_decisions/core.py
(validate, common, fibers, sufficient, conflicts, terminal, impossible_class, solve,
fixed_cost), witnessed_decisions/checker.py (check), tests/test_finite.py
(test_fiber_criterion_exhaustive_policy_enumeration,
test_two_state_oracle_against_independent_closed_form, test_adaptive_can_be_cheaper_than_fixed,
test_exact_costs_fixed_and_adaptive, test_pairwise_misses_triple,
test_reject_invalid_model_inputs), fixtures/institution.json. The code here is written anew;
no source file is imported or read at run time.

Admissions: deterministic stationary tests with total outcome tables; positive integer
prices; caps of 12 models and 10 tests; worst-case cost, no prior; the source's correctness
argument for the recurrence is a prose induction, and here it is compared with brute force
only on the census bound. The checker replays feasibility and cost, not optimality.

A pass shows: at the census bounds, the recurrence equals the brute-force minimum, NO_SOLUTION
coincides with the full-signature certificate, adaptive <= fixed (strictly cheaper on 0 of
the census A instances and 576 of the census B instances); the 585 and 144 case
counts; the fixture values 1, 11, 1, 11 and 2 versus 3; every refusal control refused. A pass
does not show: anything for more models or tests than enumerated, any expected-cost or
regret statement, anything about unreliable or repeated tests, or any mandate to act.

Omega counterpart: DAG node DER-117 (lean4/WitnessedDifference/ActionSufficiency.lean:
policy_iff_fibers, helly_no_common_action, act_min_cost, identify_min_cost over the 9 trees
on {t1, t2}). DER-117 records the general no-solution certificate as OPEN/OWED; this script
compares that certificate with the recurrence only on the census.

AuthorityEffect: None; finite integer check.
"""
from __future__ import annotations

import copy
import itertools
import json
import sys
from functools import lru_cache

LABEL = "FINITE_COMPUTATION"
SOURCE = "CW@15df75f8c153e30a7f5902447fef7e310ed10b2d"
NO_SOLUTION = "NO_SOLUTION"
MAX_MODELS = 12
MAX_TESTS = 10


class Refusal(Exception):
    def __init__(self, code: str, detail: str = "") -> None:
        Exception.__init__(self, code + (": " + detail if detail else ""))
        self.code = code


def require(cond: bool, code: str, detail: str = "") -> None:
    if not cond:
        raise Refusal(code, detail)


# ------------------------------------------------------------------ fixture validation
def validate(f: dict) -> None:
    models = f.get("models")
    require(isinstance(models, list) and 1 <= len(models) <= MAX_MODELS
            and len(set(models)) == len(models)
            and all(isinstance(m, str) for m in models), "R_MODELS")
    acts = f.get("actions")
    require(isinstance(acts, dict) and set(acts) == set(models), "R_ACTION_TABLE")
    for a in acts.values():
        require(isinstance(a, list) and all(isinstance(x, str) for x in a)
                and len(set(a)) == len(a), "R_ACTION_TABLE")
    tests = f.get("tests")
    require(isinstance(tests, dict), "R_OUTCOME_TABLE")
    require(len(tests) <= MAX_TESTS, "R_TOO_MANY_TESTS")
    for name, t in tests.items():
        cost = t.get("cost")
        require(type(cost) is int and cost > 0, "R_COST_NOT_POSITIVE", "%s: %r" % (name, cost))
        out = t.get("outcomes")
        require(isinstance(out, dict) and set(out) == set(models)
                and all(type(x) is str for x in out.values()), "R_OUTCOME_TABLE", name)


def common(f: dict, k) -> set:
    if not k:
        return set()
    s = set(f["actions"][k[0]])
    for m in k[1:]:
        s &= set(f["actions"][m])
    return s


def terminal(f: dict, k, target: str) -> bool:
    return bool(common(f, k)) if target == "action" else len(k) == 1


def split(f: dict, k, name: str) -> dict:
    out = f["tests"][name]["outcomes"]
    parts: dict = {}
    for m in k:
        parts.setdefault(out[m], []).append(m)
    return {o: tuple(v) for o, v in sorted(parts.items())}


# ------------------------------------------------------------------ 1. the recurrence
def solve(f: dict, target: str = "action"):
    """(value, tree): value an int or NO_SOLUTION; tree None when NO_SOLUTION."""
    validate(f)
    require(target in ("action", "identity"), "R_TARGET")

    @lru_cache(maxsize=None)
    def visit(k, remaining):
        if terminal(f, k, target):
            act = sorted(common(f, k))[0] if target == "action" else None
            return 0, {"models": list(k), "action": act}
        best = None
        for name in remaining:
            parts = split(f, k, name)
            if len(parts) < 2:
                continue
            rest = tuple(t for t in remaining if t != name)
            children = {o: visit(sub, rest) for o, sub in parts.items()}
            if any(v[0] == NO_SOLUTION for v in children.values()):
                continue
            cost = f["tests"][name]["cost"] + max(v[0] for v in children.values())
            cand = (cost, name, {"test": name, "children": {o: v[1] for o, v in children.items()}})
            if best is None or (cand[0], cand[1]) < (best[0], best[1]):
                best = cand
        if best is None:
            return NO_SOLUTION, None
        return best[0], best[2]

    return visit(tuple(f["models"]), tuple(sorted(f["tests"])))


# ------------------------------------------------------------------ 2. brute-force trees
def all_trees(f: dict, k, remaining):
    """Every non-repeating adaptive tree on residual k: 'stop' or (test, {outcome: tree})."""
    yield "stop"
    for name in remaining:
        parts = split(f, k, name)
        rest = tuple(t for t in remaining if t != name)
        outs = list(parts)
        for subs in itertools.product(*[list(all_trees(f, parts[o], rest)) for o in outs]):
            yield (name, dict(zip(outs, subs)))


def tree_eval(f: dict, tree, k, target: str):
    """Worst cost of the tree on residual k, or None when some leaf is not terminal."""
    if tree == "stop":
        return 0 if terminal(f, k, target) else None
    name, children = tree
    parts = split(f, k, name)
    worst = 0
    for o, sub in parts.items():
        v = tree_eval(f, children[o], sub, target)
        if v is None:
            return None
        worst = max(worst, v)
    return f["tests"][name]["cost"] + worst


def brute_force(f: dict, target: str):
    k = tuple(f["models"])
    best, count = None, 0
    for tree in all_trees(f, k, tuple(sorted(f["tests"]))):
        count += 1
        v = tree_eval(f, tree, k, target)
        if v is not None and (best is None or v < best):
            best = v
    return (NO_SOLUTION if best is None else best), count


# ------------------------------------------------------------------ 3, 4. certificate, fixed
def signature_classes(f: dict):
    groups: dict = {}
    names = sorted(f["tests"])
    for m in f["models"]:
        groups.setdefault(tuple(f["tests"][t]["outcomes"][m] for t in names), []).append(m)
    return [tuple(v) for v in groups.values()]


def impossible_class(f: dict, target: str):
    return next((k for k in signature_classes(f) if not terminal(f, k, target)), None)


def check_certificate(f: dict, cert, target: str) -> bool:
    validate(f)
    require(isinstance(cert, (list, tuple)) and len(cert) > 0 and len(set(cert)) == len(cert)
            and set(cert) <= set(f["models"]), "R_CERTIFICATE", "not a set of models")
    require(not terminal(f, tuple(cert), target), "R_CERTIFICATE", "class is terminal")
    for name, t in f["tests"].items():
        require(len({t["outcomes"][m] for m in cert}) == 1, "R_CERTIFICATE",
                "separated by " + name)
    return True


def fixed_cost(f: dict, target: str = "action"):
    validate(f)
    names = sorted(f["tests"])
    best = None
    for n in range(len(names) + 1):
        for sel in itertools.combinations(names, n):
            groups: dict = {}
            for m in f["models"]:
                groups.setdefault(tuple(f["tests"][t]["outcomes"][m] for t in sel), []).append(m)
            if all(terminal(f, tuple(g), target) for g in groups.values()):
                c = sum(f["tests"][t]["cost"] for t in sel)
                best = c if best is None or c < best else best
    return NO_SOLUTION if best is None else best


def conflicts(f: dict):
    edges = []
    for n in range(1, len(f["models"]) + 1):
        for k in itertools.combinations(f["models"], n):
            if not common(f, k) and not any(set(e) <= set(k) for e in edges):
                edges.append(k)
    return edges


# ------------------------------------------------------------------ 8. tree replay
def replay(f: dict, tree, reported_cost, target: str = "action") -> bool:
    """Feasibility and cost of a policy tree, without the solver."""
    validate(f)

    def walk(node, k, used):
        if "test" not in node:
            require(node.get("models") == list(k), "R_TREE_RESIDUAL")
            if target == "action":
                require(node.get("action") in common(f, k), "R_TREE_LEAF")
            else:
                require(len(k) == 1 and node.get("action") is None, "R_TREE_LEAF")
            return 0
        name = node["test"]
        require(name in f["tests"], "R_TREE_BRANCHES", "unknown test")
        require(name not in used, "R_TREE_REPEAT")
        parts = split(f, k, name)
        require(len(parts) > 1, "R_TREE_BRANCHES", "uninformative test")
        require(set(node.get("children", {})) == set(parts), "R_TREE_BRANCHES")
        return f["tests"][name]["cost"] + max(
            walk(node["children"][o], parts[o], used | {name}) for o in parts)

    cost = walk(tree, tuple(f["models"]), frozenset())
    require(type(reported_cost) is int and reported_cost == cost, "R_TREE_COST",
            "%r != %r" % (reported_cost, cost))
    return True


# ------------------------------------------------------------------ fixtures
def institution() -> dict:
    return {
        "id": "three-way-v1",
        "models": ["m1", "m2", "m3"],
        "actions": {"m1": ["a", "b"], "m2": ["b", "c"], "m3": ["a", "c"]},
        "tests": {
            "t1": {"cost": 1, "outcomes": {"m1": "0", "m2": "1", "m3": "1"}},
            "t2": {"cost": 10, "outcomes": {"m1": "0", "m2": "0", "m3": "1"}},
        },
    }


def four_models() -> dict:
    ms = ["00", "01", "10", "11"]
    return {
        "models": ms,
        "actions": {m: [m] for m in ms},
        "tests": {
            "root": {"cost": 1, "outcomes": dict(zip(ms, ["0", "0", "1", "1"]))},
            "left": {"cost": 1, "outcomes": dict(zip(ms, ["0", "1", "0", "0"]))},
            "right": {"cost": 1, "outcomes": dict(zip(ms, ["0", "0", "0", "1"]))},
        },
    }


# ------------------------------------------------------------------ 5. fiber criterion
def fibers(mapping: dict):
    return [tuple(p for p in mapping if mapping[p] == d) for d in sorted(set(mapping.values()))]


def sufficient(mapping: dict, actions: dict) -> bool:
    for k in fibers(mapping):
        s = set(actions[k[0]])
        for p in k[1:]:
            s &= set(actions[p])
        if not s:
            return False
    return True


def policy_census():
    subsets = [set(), {0}, {1}, {0, 1}]
    cases = disagreements = 0
    for n in range(4):
        for labels in itertools.product(range(2), repeat=n):
            q = dict(enumerate(labels))
            for sets in itertools.product(subsets, repeat=n):
                actions = dict(enumerate(sets))
                exists = any(all(policy[q[p]] in actions[p] for p in q)
                             for policy in itertools.product(range(2), repeat=2))
                if sufficient(q, actions) != exists:
                    disagreements += 1
                cases += 1
    return cases, disagreements


# ------------------------------------------------------------------ 6. two-model form
def two_model_census():
    cases = disagreements = 0
    for acts in itertools.product([["a"], ["b"], ["a", "b"]], repeat=2):
        for values in itertools.product(["0", "1"], repeat=4):
            f = {"models": ["x", "y"], "actions": dict(zip(["x", "y"], acts)),
                 "tests": {"u": {"cost": 2, "outcomes": dict(zip(["x", "y"], values[:2]))},
                           "v": {"cost": 5, "outcomes": dict(zip(["x", "y"], values[2:]))}}}
            sep = [t["cost"] for t in f["tests"].values() if t["outcomes"]["x"] != t["outcomes"]["y"]]
            expected = 0 if set(acts[0]) & set(acts[1]) else (min(sep) if sep else NO_SOLUTION)
            if solve(f)[0] != expected:
                disagreements += 1
            cases += 1
    return cases, disagreements


# ------------------------------------------------------------------ 2-4. the census
PRICE_PAIRS = ((1, 1), (1, 10), (3, 2))


def census():
    ms = ["m1", "m2", "m3"]
    action_sets = [[], ["a"], ["b"], ["a", "b"]]
    columns = list(itertools.product(["0", "1"], repeat=3))
    out = {"instances": 0, "brute_disagreements": 0, "certificate_disagreements": 0,
           "fixed_below_adaptive": 0, "adaptive_strictly_cheaper": 0, "no_solution": 0,
           "trees_enumerated": 0}
    for acts in itertools.product(action_sets, repeat=3):
        for c1, c2 in itertools.product(columns, repeat=2):
            for p1, p2 in PRICE_PAIRS:
                f = {"models": ms, "actions": dict(zip(ms, acts)),
                     "tests": {"t1": {"cost": p1, "outcomes": dict(zip(ms, c1))},
                               "t2": {"cost": p2, "outcomes": dict(zip(ms, c2))}}}
                for target in ("action", "identity"):
                    out["instances"] += 1
                    v, tree = solve(f, target)
                    b, cnt = brute_force(f, target)
                    out["trees_enumerated"] += cnt
                    if v != b:
                        out["brute_disagreements"] += 1
                    cert = impossible_class(f, target)
                    if (v == NO_SOLUTION) != (cert is not None):
                        out["certificate_disagreements"] += 1
                    if v == NO_SOLUTION:
                        out["no_solution"] += 1
                    else:
                        replay(f, tree, v, target)
                    fx = fixed_cost(f, target)
                    if (fx == NO_SOLUTION) != (v == NO_SOLUTION):
                        out["fixed_below_adaptive"] += 1
                    elif v != NO_SOLUTION:
                        if fx < v:
                            out["fixed_below_adaptive"] += 1
                        elif v < fx:
                            out["adaptive_strictly_cheaper"] += 1
    return out


def census_four():
    """Four models 00..11 with singleton actions (identity-equivalent action target), every
    ordered triple of binary outcome columns for three tests priced 1, 2 and 3."""
    ms = ["00", "01", "10", "11"]
    columns = list(itertools.product(["0", "1"], repeat=4))
    out = {"instances": 0, "brute_disagreements": 0, "certificate_disagreements": 0,
           "fixed_below_adaptive": 0, "adaptive_strictly_cheaper": 0, "no_solution": 0,
           "trees_enumerated": 0}
    for cols in itertools.product(columns, repeat=3):
        f = {"models": ms, "actions": {m: [m] for m in ms},
             "tests": {"t%d" % i: {"cost": i + 1, "outcomes": dict(zip(ms, c))}
                       for i, c in enumerate(cols)}}
        out["instances"] += 1
        v, tree = solve(f, "action")
        b, cnt = brute_force(f, "action")
        out["trees_enumerated"] += cnt
        if v != b:
            out["brute_disagreements"] += 1
        if (v == NO_SOLUTION) != (impossible_class(f, "action") is not None):
            out["certificate_disagreements"] += 1
        fx = fixed_cost(f, "action")
        if v == NO_SOLUTION:
            out["no_solution"] += 1
            if fx != NO_SOLUTION:
                out["fixed_below_adaptive"] += 1
            continue
        replay(f, tree, v, "action")
        if fx == NO_SOLUTION or fx < v:
            out["fixed_below_adaptive"] += 1
        elif v < fx:
            out["adaptive_strictly_cheaper"] += 1
    return out


# ------------------------------------------------------------------ refusal controls
def refusal_controls():
    """(name, expected code, code raised or None)."""
    rows = []

    def attempt(name, code, fn):
        try:
            fn()
            rows.append((name, code, None))
        except Refusal as r:
            rows.append((name, code, r.code))

    base = institution()
    for bad in (0, -1, True, 1.5):
        f = copy.deepcopy(base)
        f["tests"]["t1"]["cost"] = bad
        attempt("cost_%r" % (bad,), "R_COST_NOT_POSITIVE", lambda f=f: solve(f))
    f = copy.deepcopy(base)
    del f["tests"]["t2"]["outcomes"]["m3"]
    attempt("partial_outcome_table", "R_OUTCOME_TABLE", lambda f=f: solve(f))
    f = copy.deepcopy(base)
    f["models"] = ["m%d" % i for i in range(13)]
    attempt("thirteen_models", "R_MODELS", lambda f=f: solve(f))
    f = copy.deepcopy(base)
    for i in range(9):
        f["tests"]["x%d" % i] = {"cost": 1, "outcomes": {"m1": "0", "m2": "0", "m3": "0"}}
    attempt("eleven_tests", "R_TOO_MANY_TESTS", lambda f=f: solve(f))
    f = copy.deepcopy(base)
    del f["actions"]["m2"]
    attempt("action_table_missing_model", "R_ACTION_TABLE", lambda f=f: solve(f))

    v, tree = solve(base, "action")
    mutations = (
        ("tree_wrong_residual", "R_TREE_RESIDUAL",
         lambda t: t["children"]["1"].update(models=["m2"])),
        ("tree_dropped_branch", "R_TREE_BRANCHES", lambda t: t["children"].pop("0")),
        ("tree_leaf_action_not_common", "R_TREE_LEAF",
         lambda t: t["children"]["1"].update(action="b")),
    )
    for name, code, mut in mutations:
        t = copy.deepcopy(tree)
        mut(t)
        attempt(name, code, lambda t=t: replay(base, t, v))
    attempt("tree_understated_cost", "R_TREE_COST", lambda: replay(base, tree, 0))
    vi, ti = solve(base, "identity")
    t = copy.deepcopy(ti)
    inner = t["children"]["1"]
    inner["children"]["0"] = {"test": inner["test"], "children": {"0": inner["children"]["0"]}}
    attempt("tree_repeated_test", "R_TREE_REPEAT", lambda t=t: replay(base, t, vi, "identity"))
    fc = copy.deepcopy(base)
    fc["tests"]["constant"] = {"cost": 1, "outcomes": {"m1": "0", "m2": "0", "m3": "0"}}
    t = {"test": "constant", "children": {"0": copy.deepcopy(ti)}}
    attempt("tree_uninformative_test", "R_TREE_BRANCHES",
            lambda t=t: replay(fc, t, vi + 1, "identity"))
    f = copy.deepcopy(base)
    f["tests"] = {"constant": {"cost": 1, "outcomes": {"m1": "0", "m2": "0", "m3": "0"}}}
    attempt("certificate_valid_control_accepted", None,
            lambda f=f: check_certificate(f, impossible_class(f, "action"), "action"))
    attempt("certificate_separated_members", "R_CERTIFICATE",
            lambda: check_certificate(base, ["m1", "m2"], "identity"))
    attempt("certificate_terminal_class", "R_CERTIFICATE",
            lambda f=f: check_certificate(f, ["m1", "m2"], "action"))
    return rows


EXPECTED = {
    "institution": {"action": 1, "identity": 11, "fixed_action": 1, "fixed_identity": 11,
                    "conflicts": [["m1", "m2", "m3"]], "action_root_test": "t1"},
    "four_models": {"adaptive": 2, "fixed": 3},
    "policy_census": {"cases": 585, "disagreements": 0},
    "two_model": {"cases": 144, "disagreements": 0},
    "census": {"instances": 24576, "brute_disagreements": 0, "certificate_disagreements": 0,
               "fixed_below_adaptive": 0, "adaptive_strictly_cheaper": 0,
               "no_solution": 15576, "trees_enumerated": 196608},
    "census_four": {"instances": 4096, "brute_disagreements": 0, "certificate_disagreements": 0,
                    "fixed_below_adaptive": 0, "adaptive_strictly_cheaper": 576,
                    "no_solution": 2416, "trees_enumerated": 488704},
    "refusals_refused": 16,
}


def compute():
    inst = institution()
    va, ta = solve(inst, "action")
    vi, _ = solve(inst, "identity")
    fm = four_models()
    pc = policy_census()
    tm = two_model_census()
    return {
        "institution": {"action": va, "identity": vi,
                        "fixed_action": fixed_cost(inst, "action"),
                        "fixed_identity": fixed_cost(inst, "identity"),
                        "conflicts": [list(e) for e in conflicts(inst)],
                        "action_root_test": ta["test"]},
        "four_models": {"adaptive": solve(fm)[0], "fixed": fixed_cost(fm)},
        "policy_census": {"cases": pc[0], "disagreements": pc[1]},
        "two_model": {"cases": tm[0], "disagreements": tm[1]},
        "census": census(),
        "census_four": census_four(),
    }


def run_checks(expected=EXPECTED, computed=None):
    try:
        got = copy.deepcopy(computed) if computed is not None else compute()
    except Refusal as r:
        return {"ok": False, "mismatches": [{"count": "compute", "got": r.code, "expected": None}],
                "label": LABEL, "source": SOURCE, "results": {}}
    mism = []
    for key in ("institution", "four_models", "policy_census", "two_model", "census",
                "census_four"):
        for k, e in expected[key].items():
            if got[key].get(k) != e:
                mism.append({"count": "%s.%s" % (key, k), "got": got[key].get(k), "expected": e})
    rows = refusal_controls()
    refused = 0
    for name, code, raised in rows:
        if raised != code:
            mism.append({"count": "refusal:" + name, "got": raised, "expected": code})
        elif code is not None:
            refused += 1
    if refused != expected["refusals_refused"]:
        mism.append({"count": "refusals_refused", "got": refused,
                     "expected": expected["refusals_refused"]})
    got["refusals"] = [{"name": n, "expected": c, "raised": r} for n, c, r in rows]
    return {"ok": not mism, "mismatches": mism, "label": LABEL, "source": SOURCE,
            "results": got}


def main(argv=None):
    r = run_checks()
    print(json.dumps(r, sort_keys=True))
    print("PASS" if r["ok"] else "FAIL")
    return 0 if r["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
