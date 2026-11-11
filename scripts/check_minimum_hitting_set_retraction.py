#!/usr/bin/env python3
"""Finite computation: all cardinality-minimum retractions (hitting sets of conflict sets
over non-axiom hypotheses) by two independent methods, a weight stage that keeps the
least-weight ones among them, a census over a stated finite class, and three property
checks.

What is computed. Objects: a hypothesis universe {0,..,4}, a subset marked as axioms
(never retracted), and a family of conflict sets (nonempty sets of hypotheses that cannot
all be kept). A retraction R is a subset of the NON-AXIOM hypotheses meeting every
conflict set. Wherever "minimum" appears below, the task is "restore consistency", the
comparison class is "all subsets of the non-axiom hypotheses", and the cost measure is
first |R| (cardinality); then, among the sets of minimum cardinality, the weight sum
(the sum over R of the entrenchment weight of h, which is the rank h+1 in this script);
then the sorted tuple of hypothesis numbers (lexicographic, ordering only). Two sets of
results are reported: "cardinality-minimum" (all sets of least |R|) and "weight-minimum"
(those cardinality-minimum sets whose weight sum is least). The legacy function returns
the weight-minimum sets; the cardinality-minimum counts are an intermediate stage.
- Method A (brute force): every subset of the non-axiom hypotheses is tested (bitmasks).
- Method B (independent): iterative deepening on |R| = 0, 1, 2, ... with a branch on the
  first unhit conflict set (frozensets), stopping at the first size that yields a hitting
  set. A and B share only the instance encoding. Disagreements are counted.
- Weight stage (separate function): from the cardinality-minimum sets keep those with the
  least weight sum; reimplemented from the definition above, weight of h = h+1 here (the
  legacy weights are per-hypothesis numbers; the fixed ranks are this script's choice).
  Reported: instances whose cardinality-minimum set is not unique, and instances whose
  weight-minimum set is still not unique.
- Three property checks, run on every weight-minimum set (the sets the legacy function
  returns) of every instance that has a hitting set: (a) no conflict set lies inside the
  kept set (this is the definition of a retraction, so it is a definitional check); (b) an
  instance with no conflict sets gives the empty retraction; (c) no axiom is retracted,
  with a negative case in which a retraction containing an axiom is refused. These are not
  an audit of the legacy postulate checker (verify_agm_postulates), which works on
  formulas, deactivation and receipts; that audit is not reproduced.
- No conflicts: here the instance has a size-0 minimum (the empty retraction, 32
  instances); the legacy function returns the list holding the empty set in that case.
- Refusal: an instance with a conflict set made only of axioms has no retraction and is
  refused (counted, never silently dropped).
- The legacy retraction routine works on conflict sets of hypotheses only (its universe is
  the union of the conflict sets); axioms are modelled here as a marked subset that may
  occur inside conflict sets, which is a change of encoding.

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
research/x302_operational_reasoning/reasoning.py (compute_minimal_retractions),
research/x302_operational_reasoning/tests/test_reasoning.py,
research/x302_operational_reasoning/lean/OperationalReasoning.lean (IsHittingSet).

Bound: 5 hypotheses; every axiom set (2^5 = 32 choices); every family of at most 3
distinct nonempty conflict sets (1 + 31 + 465 + 4495 = 4992 families); so 4992 * 32 =
159744 instances. Fixed ranks h+1. Empty conflict sets are outside the class.

Cost measure: subsets of the non-axiom hypotheses examined by method A, summed over the
instances that have a retraction (refused instances add 0; method B's work is not
counted).

The minimality negative case is checked against the same exhaustive search (method A);
method B is used only in the census comparison.

A pass shows: at this bound, A and B return identical sets of cardinality-minimum
retractions and the three property checks hold on every weight-minimum set, with the
stated counts. A pass does not show:
anything for more hypotheses or conflict sets, any statement about the legacy tests (34
passing there; not reproduced here), or any general claim about belief revision.

Omega Lean counterpart: none found. lean4/PricedObservation.lean mentions a weighted
hitting-set optimum (fixedOpt_spec) but over suites of instruments (Suite k), a different
carrier; no theorem of it is instantiated here. See the hunk file for the grep commands.

AuthorityEffect: None; finite check. Arithmetic is integers only.
"""
from __future__ import annotations

import itertools
import json
import sys
from collections import Counter

LABEL = "FINITE_COMPUTATION"
N = 5
MAX_CONFLICTS = 3
BOUND = ("5 hypotheses, all 32 axiom sets, all families of at most 3 distinct nonempty "
         "conflict sets (4992 families, 159744 instances), ranks h+1")

EXPECTED = {
    "families": 4992,
    "instances": 159744,
    "refused_all_axiom_conflict": 68556,
    "with_retraction": 91188,
    "min_size_distribution": {"0": 32, "1": 48851, "2": 41200, "3": 1105},
    "non_unique_minimum": 24511,
    "method_disagreements": 0,
    "non_unique_after_weight": 111,
    "property_checks": 91299,
    "property_failures": {"conflict_survives": 0, "nonempty_without_conflicts": 0,
                          "axiom_retracted": 0},
    "negative_cases_refused": 4,
}


def rank(h):
    return h + 1


def order_key(r):
    return (len(r), sum(rank(h) for h in r), tuple(sorted(r)))


# ------------------------------------------------------------ method A (bitmasks)
def method_a(axioms, conflicts):
    """Return (sorted list of minimum retractions as tuples, subsets examined) or
    (None, examined) when refused."""
    amask = sum(1 << a for a in axioms)
    cm = [sum(1 << h for h in c) for c in conflicts]
    if any(c & ~amask == 0 for c in cm):
        return None, 0
    free = [h for h in range(N) if h not in axioms]
    best, found, seen = None, [], 0
    for bits in range(1 << len(free)):
        seen += 1
        mask = sum(1 << free[i] for i in range(len(free)) if bits >> i & 1)
        if all(mask & c for c in cm):
            size = bin(mask).count("1")
            if best is None or size < best:
                best, found = size, [mask]
            elif size == best:
                found.append(mask)
    sets = [tuple(h for h in range(N) if m >> h & 1) for m in found]
    return sorted(sets, key=order_key), seen


# ------------------------------------------------------------ method B (branching)
def method_b(axioms, conflicts):
    fam = [frozenset(c) for c in conflicts]
    if any(c <= frozenset(axioms) for c in fam):
        return None
    free = frozenset(range(N)) - frozenset(axioms)

    def grow(chosen, budget, out):
        unhit = next((c for c in fam if not (c & chosen)), None)
        if unhit is None:
            out.add(chosen)
            return
        if budget == 0:
            return
        for h in sorted(unhit & free):
            grow(chosen | {h}, budget - 1, out)

    for k in range(len(free) + 1):
        out = set()
        grow(frozenset(), k, out)
        if out:
            return sorted((tuple(sorted(r)) for r in out), key=order_key)
    return []


# ------------------------------------------------------------ verifiers
def is_hitting(r, conflicts):
    return all(set(r) & set(c) for c in conflicts)


def verify_retraction(r, axioms, conflicts):
    """Return a list of reasons for refusal (empty means accepted as a retraction)."""
    why = []
    if set(r) & set(axioms):
        why.append("retracts an axiom")
    if not is_hitting(r, conflicts):
        why.append("does not hit every conflict set")
    return why


def verify_minimum(r, axioms, conflicts):
    """Accept only a retraction of least cardinality (class: subsets of non-axiom
    hypotheses; cost: |R|), checked against method A."""
    why = verify_retraction(r, axioms, conflicts)
    mins, _ = method_a(axioms, conflicts)
    if mins is None:
        why.append("no retraction exists")
    elif not why and len(r) != len(mins[0]):
        why.append("not of minimum cardinality")
    return why


def weight(r):
    """Entrenchment weight sum of a retraction (weight of h is rank(h) = h+1)."""
    return sum(rank(h) for h in r)


def weight_stage(card_min):
    """From the cardinality-minimum sets keep those of least weight sum."""
    if not card_min:
        return []
    w = min(weight(r) for r in card_min)
    return [r for r in card_min if weight(r) == w]


def property_checks(axioms, conflicts, r):
    """Keys of failed checks for one retraction r: (a) a conflict set lies inside the
    kept set (definitional), (b) nonempty retraction although there are no conflicts,
    (c) an axiom is retracted."""
    kept = set(range(N)) - set(r)
    bad = []
    if any(set(c) <= kept for c in conflicts):
        bad.append("conflict_survives")
    if not conflicts and r:
        bad.append("nonempty_without_conflicts")
    if set(r) & set(axioms):
        bad.append("axiom_retracted")
    return bad


# ------------------------------------------------------------ census
def families():
    subsets = [c for k in range(1, N + 1) for c in itertools.combinations(range(N), k)]
    for m in range(MAX_CONFLICTS + 1):
        for fam in itertools.combinations(subsets, m):
            yield fam


def axiom_sets():
    for k in range(N + 1):
        yield from itertools.combinations(range(N), k)


def census():
    out = {"families": 0, "instances": 0, "refused_all_axiom_conflict": 0,
           "with_retraction": 0, "non_unique_minimum": 0, "non_unique_after_weight": 0,
           "method_disagreements": 0, "property_checks": 0, "cost": 0}
    dist = Counter()
    fails = Counter({k: 0 for k in EXPECTED["property_failures"]})
    axs = list(axiom_sets())
    for fam in families():
        out["families"] += 1
        for ax in axs:
            out["instances"] += 1
            a, seen = method_a(ax, fam)
            b = method_b(ax, fam)
            out["cost"] += seen
            if a != b:
                out["method_disagreements"] += 1
            if a is None:
                out["refused_all_axiom_conflict"] += 1
                continue
            out["with_retraction"] += 1
            dist[len(a[0])] += 1
            if len(a) > 1:
                out["non_unique_minimum"] += 1
            wmin = weight_stage(a)
            if len(wmin) > 1:
                out["non_unique_after_weight"] += 1
            for r in wmin:
                out["property_checks"] += 1
                for k in property_checks(ax, fam, r):
                    fails[k] += 1
    out["min_size_distribution"] = {str(k): dist[k] for k in sorted(dist)}
    out["property_failures"] = dict(fails)
    return out


# ------------------------------------------------------------ controls
def control():
    """Hand-known: conflicts {0,1},{0,2},{1,2}, no axioms. Minimum size 2; the three
    candidates {0,1},{0,2},{1,2} have rank sums 3,4,5; the selected one is (0,1);
    the weight stage keeps only (0,1)."""
    conf = [(0, 1), (0, 2), (1, 2)]
    a, _ = method_a((), conf)
    b = method_b((), conf)
    ok = (a == b == [(0, 1), (0, 2), (1, 2)]
          and weight_stage(a) == [(0, 1)] and not verify_minimum(a[0], (), conf) and not property_checks((), conf, a[0]))
    return ok


def negative_cases():
    """Each entry: (name, refused?). A False value is a failure of the check."""
    conf = [(0, 1), (2, 3)]
    res = {}
    res["non_hitting_set {0} on {0,1},{2,3}"] = bool(verify_retraction((0,), (), conf))
    # {0,1,2,3} hits both but |R|=4 > 2: refused by the minimality check
    res["non_minimum_hitting_set {0,1,2,3} on {0,1},{2,3}"] = (
        not verify_retraction((0, 1, 2, 3), (), conf)
        and bool(verify_minimum((0, 1, 2, 3), (), conf)))
    res["all_axiom_conflict {1,2} with axioms {1,2}"] = (
        method_a((1, 2), [(1, 2)])[0] is None and method_b((1, 2), [(1, 2)]) is None)
    # a retraction containing an axiom is refused by both the verifier and check (c)
    res["axiom_in_retraction {1} with axioms {1} on {0,1}"] = (
        bool(verify_retraction((1,), (1,), [(0, 1)]))
        and property_checks((1,), [(0, 1)], (1,)) == ["axiom_retracted"])
    return res


def run_checks(expected=EXPECTED):
    c = census()
    neg = negative_cases()
    got = {
        "families": c["families"], "instances": c["instances"],
        "refused_all_axiom_conflict": c["refused_all_axiom_conflict"],
        "with_retraction": c["with_retraction"],
        "min_size_distribution": c["min_size_distribution"],
        "non_unique_minimum": c["non_unique_minimum"],
        "non_unique_after_weight": c["non_unique_after_weight"],
        "method_disagreements": c["method_disagreements"],
        "property_checks": c["property_checks"],
        "property_failures": c["property_failures"],
        "negative_cases_refused": sum(1 for v in neg.values() if v),
    }
    mism = [{"count": k, "expected": expected.get(k), "got": v}
            for k, v in got.items() if expected.get(k) != v]
    ctl = control()
    if not ctl:
        mism.append({"count": "control", "expected": True, "got": False})
    for name, refused in neg.items():
        if not refused:
            mism.append({"count": "negative:" + name, "expected": "refused", "got": "accepted"})
    res = dict(got)
    res.update({"ok": not mism, "mismatches": mism, "label": LABEL, "bound": BOUND,
                "cost": c["cost"], "control_ok": ctl, "negative_cases": neg})
    return res


def main(argv=None):
    res = run_checks()
    print(json.dumps(res, sort_keys=True))
    print("PASS" if res["ok"] else "FAIL")
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
