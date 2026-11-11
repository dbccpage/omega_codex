#!/usr/bin/env python3
"""Finite computation: is the identification of two terms undone by one change?  The bare
criterion against an exhaustive search over every single change, and the three-outcome
leftover classification, on all small states.

What is computed, on which objects.  A state is a number n of terms 0..n-1 and a finite
multiset of assertions (q, x, y) with q in {r, s} and x, y < n (the Omega carrier `St`: a term
count and a list of atoms; the list order is ignored, so a multiset is the same data).  The
four single changes are the module's `Step`: add a term, add an assertion over existing terms,
remove an asserted assertion, identify two distinct terms u != v (u glued to v, the last term
written in the freed place).  "Undone" means: some one change after the identification gives a
state that is the start up to a bijective renaming of the terms and any order of the assertions.
  Path (i), search: for every state and every ordered pair u != v, apply the identification,
  try EVERY single change of the result, and compare the outcome with the start by an explicit
  search over all bijections of the terms.
  Path (ii), criterion: u or v occurs in no assertion (is bare).
The two paths share only the encoding of a state.  Counted: states, (state, pair) instances,
undone and not undone, disagreements.  Leftover outcomes (nothing left: the size rose;
clearable: the size fell and the change is undone; uncleared: the size fell and it is not
undone) are counted for the identifications and for every change of every state, with
pairwise exclusivity and coverage at the bound.  At the bound, coverage of the three outcomes
follows from the size change of each move plus the undone test, so the coverage count carries
little beyond the criterion comparison.
Argument-order count: instances where the outcome for (u, v) differs from the outcome for
(v, u).  This follows from the symmetric criterion (u or v is bare), so it is near trivial;
it is not the legacy open item O2.
Relation-exchange count: for every state and every ordered pair, the outcome (undone or not,
and which of the three leftover outcomes) on the state with its two relations r and s
exchanged is compared with the outcome on the original state; instances and differences are
counted.  This is a finite observation of the identification case of the legacy statement
that exchanging the two relations leaves the leftover unchanged (open item O2); it does not
settle O2 in general (larger states, the full leftover function).  Control: the empty
two-term state.

Source: H3V7N5QF at revision e38945d146faaa2c60dcae96cb6b6c6c5123bf38, paths
code/tenth/invariants.py (bare_criterion), code/tenth/leftover.py (restores_in_one),
evidence/tenth/summary.json, paper/tenth/paper.md (D8, open items O1 and O2).  The code here
is written anew from what those files compute.

Bound: terms n <= 4 and at most 3 assertions (relations r and s, each over terms < n),
including n = 0 and n = 1, which have no pair.  The legacy evidence reaches bound 2 or 3 on
terms but on states REACHED from the empty state in a given number of rounds (with
multiplicities); this census is over ALL states of the stated bound, so the legacy counts
(for example 7986 changes at bound 2, 8 rounds) are a different class of objects and are
not reproduced.  The legacy agreement (identify_disagreements empty) is mirrored by the
disagreement count here.

Cost measure: single changes examined by path (i) (each one followed by a renaming
search), reported as `cost`; the cost counts changes examined, not renamings.  Renamings
tried (permutations compared, up to 24 per change, over the whole run including the all-change classification) are counted separately as `renamings_tried`.
This counts work done, it is not a bound on work for larger states.

A pass shows: at this bound, for every state and ordered pair, the exhaustive search and the
bare criterion agree; the leftover outcomes are pairwise exclusive and every examined
change fell in one of the three outcomes (at the stated bound only); the argument-order and
relation-exchange differences are the printed numbers; the control holds; the negative cases are refused.
A pass does not show: the criterion for larger states, totality of the classification in
general (that needs a decision of "undone"), the legacy open item O2 in general (the relation exchange was observed only for
identifications at this bound),
restoration by two or more changes, or anything about states with terms outside 0..n-1.

Omega Lean module: WitnessedDifference.IdentificationUndo (DER-146).  Differences: the state
here has multisets of well-formed atoms (every term below n), while `St` allows any list;
the renaming here is a bijection of 0..n-1 (as in `Renaming`, the legacy uses permutations of
all terms and multiplicity functions); changes are the module's four `Step` kinds.
Instantiated theorems: undone_identify_iff_bare (undone count = bare count),
undone_of_bare and bare_of_undone (the two directions, counted separately),
exact_undo_gives_bare (exact restorations all have a bare term), addition_nothing_left
(every addition is nothing-left), removal_clearable (every removal on these well-formed
states is clearable), identify_clearable_iff and identify_uncleared_iff (the two identification
outcomes), outcomes_exclusive_nl_cl and outcomes_exclusive_cl_un (exclusivity),
twoEmpty_identify_restored (the control).

AuthorityEffect: None; finite integer check.
"""
from __future__ import annotations

import itertools
import json
import sys
import time

LABEL = "FINITE_COMPUTATION"
MAX_TERMS = 4
MAX_ASSERTIONS = 3
BOUND = ("states with n <= 4 terms and at most 3 assertions (relations r, s over terms < n); "
         "ordered pairs u != v; single changes: add term, add assertion, remove, identify")

EXPECTED = {
    "states": 8051,
    "instances": 86850,
    "undone": 31898,
    "not_undone": 54952,
    "disagreements": 0,
    "nothing_left": 0,
    "clearable": 31898,
    "uncleared": 54952,
    "not_exclusive": 0,
    "not_covered": 0,
    "argument_order_differences": 0,
    "relation_exchange_instances": 86850,
    "relation_exchange_differences": 0,
    "exact_undo_instances": 9670,
    "exact_undo_without_bare": 0,
    "all_changes": 351365,
    "all_nothing_left": 242771,
    "all_clearable": 53642,
    "all_uncleared": 54952,
    "additions_not_nothing_left": 0,
    "removals_not_clearable": 0,
    "cost": 1459242,
    "renamings_tried": 7792395,
}


# ------------------------------------------------------------------ encoding

def all_states(max_terms=MAX_TERMS, max_asserts=MAX_ASSERTIONS):
    """Every state (n, sorted tuple of atoms) of the bound."""
    for n in range(max_terms + 1):
        atoms = [(q, x, y) for q in (0, 1) for x in range(n) for y in range(n)]
        for k in range(max_asserts + 1):
            for combo in itertools.combinations_with_replacement(atoms, k):
                yield (n, combo)


def exchange_relations(state):
    """The same terms with the two relations r and s exchanged."""
    return (state[0], tuple(sorted((1 - q, x, y) for q, x, y in state[1])))


def size(state):
    return state[0] + len(state[1])


# ------------------------------------------------- path (i): search over changes

def glue_term(n, u, v, w):
    """Where term w goes when u and v are identified in n terms."""
    w = u if w == v else w
    return v if w == n - 1 else w


def do_identify(state, u, v):
    n, a = state
    return (n - 1, tuple(sorted((q, glue_term(n, u, v, x), glue_term(n, u, v, y)) for q, x, y in a)))


def all_changes(state):
    """Every state one change away (a list of (kind, result))."""
    n, a = state
    out = [("term", (n + 1, a))]
    for q in (0, 1):
        for x in range(n):
            for y in range(n):
                out.append(("add", (n, tuple(sorted(a + ((q, x, y),))))))
    for atom in set(a):
        rest = list(a)
        rest.remove(atom)
        out.append(("remove", (n, tuple(rest))))
    for u in range(n):
        for v in range(n):
            if u != v:
                out.append(("identify", do_identify(state, u, v)))
    return out


RENAMINGS_TRIED = [0]


def renaming_search(k, g):
    """Is state g the state k with terms renamed by a bijection of 0..n-1 (any order)?"""
    if k[0] != g[0] or len(k[1]) != len(g[1]):
        return False
    target = sorted(g[1])
    for perm in itertools.permutations(range(k[0])):
        RENAMINGS_TRIED[0] += 1
        if sorted((q, perm[x], perm[y]) for q, x, y in k[1]) == target:
            return True
    return False


def undone_by_search(g, u, v):
    """Does some single change after identifying u, v give g back up to renaming?"""
    h = do_identify(g, u, v)
    for _, k in all_changes(h):
        CHANGES_EXAMINED[0] += 1
        if renaming_search(k, g):
            return True
    return False


CHANGES_EXAMINED = [0]


def exact_undo_by_search(g, u, v):
    h = do_identify(g, u, v)
    return any(k == g for _, k in all_changes(h))


# ------------------------------------------------------ path (ii): the criterion

def occurs(state, t):
    return any(t in (x, y) for _, x, y in state[1])


def undone_by_criterion(g, u, v):
    return (not occurs(g, u)) or (not occurs(g, v))


# --------------------------------------------- verifier of a claimed restoration

def verify_restoration(g, k, f):
    """Is k, with its terms moved by the list f (a bijection of 0..n-1), equal to g as a
    multiset of assertions?  Independent of the search above."""
    n = g[0]
    if k[0] != n or sorted(f) != list(range(n)) or len(f) != n:
        return False
    return sorted((q, f[x], f[y]) for q, x, y in k[1]) == sorted(g[1])


def find_witness(g, k):
    """A renaming list f making k equal to g, or None."""
    if k[0] != g[0]:
        return None
    for f in itertools.permutations(range(k[0])):
        if verify_restoration(g, k, list(f)):
            return list(f)
    return None


# ------------------------------------------------------- leftover outcomes

def outcome_holds(which, g, h, undone):
    s_g, s_h = size(g), size(h)
    if which == "nothing_left":
        return s_h == s_g + 1
    if which == "clearable":
        return s_h + 1 == s_g and undone
    return s_h + 1 == s_g and not undone


def undone_after_change(g, h):
    return any(renaming_search(k, g) for _, k in all_changes(h))


# ------------------------------------------------------------------ the census

def census(max_terms=MAX_TERMS, max_asserts=MAX_ASSERTIONS):
    res = {k: 0 for k in EXPECTED}
    exchange_outcome = {}
    CHANGES_EXAMINED[0] = 0
    RENAMINGS_TRIED[0] = 0
    for g in all_states(max_terms, max_asserts):
        res["states"] += 1
        n = g[0]
        outcome_of = {}
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                res["instances"] += 1
                by_search = undone_by_search(g, u, v)
                by_crit = undone_by_criterion(g, u, v)
                if by_search:
                    res["undone"] += 1
                else:
                    res["not_undone"] += 1
                if by_search != by_crit:
                    res["disagreements"] += 1
                if exact_undo_by_search(g, u, v):
                    res["exact_undo_instances"] += 1
                    if not by_crit:
                        res["exact_undo_without_bare"] += 1
                h = do_identify(g, u, v)
                holding = [w for w in ("nothing_left", "clearable", "uncleared")
                           if outcome_holds(w, g, h, by_search)]
                if len(holding) > 1:
                    res["not_exclusive"] += 1
                if len(holding) == 0:
                    res["not_covered"] += 1
                for w in holding:
                    res[w] += 1
                outcome_of[(u, v)] = holding[0] if holding else None
                exchange_outcome[(g, u, v)] = (by_search, outcome_of[(u, v)])
        for u in range(n):
            for v in range(u + 1, n):
                if outcome_of[(u, v)] != outcome_of[(v, u)]:
                    res["argument_order_differences"] += 1
        # the classification of every change of this state
        for kind, h in all_changes(g):
            if kind == "identify":
                continue  # counted above, with its search
            res["all_changes"] += 1
            und = undone_after_change(g, h) if size(h) < size(g) else False
            holding = [w for w in ("nothing_left", "clearable", "uncleared")
                       if outcome_holds(w, g, h, und)]
            if len(holding) != 1:
                res["not_exclusive" if len(holding) > 1 else "not_covered"] += 1
            for w in holding:
                res["all_" + w] += 1
            if kind in ("term", "add") and holding != ["nothing_left"]:
                res["additions_not_nothing_left"] += 1
            if kind == "remove" and holding != ["clearable"]:
                res["removals_not_clearable"] += 1
    # relation exchange: the same outcome on the state with r and s exchanged
    for (g, u, v), out in exchange_outcome.items():
        res["relation_exchange_instances"] += 1
        if exchange_outcome[(exchange_relations(g), u, v)] != out:
            res["relation_exchange_differences"] += 1
    # fold the identifications into the all-change counts
    res["all_changes"] += res["instances"]
    res["all_nothing_left"] += res["nothing_left"]
    res["all_clearable"] += res["clearable"]
    res["all_uncleared"] += res["uncleared"]
    res["cost"] = CHANGES_EXAMINED[0]
    res["renamings_tried"] = RENAMINGS_TRIED[0]
    return res


# ------------------------------------------------------------------- controls

TWO_EMPTY = (2, ())
ONE_TERM = (1, ())
TWO_BETWEEN = (2, ((0, 0, 1),))
ONE_BARE = (2, ((0, 0, 0),))   # term 1 is bare, term 0 is not


def wrong_both_bare(g, u, v):
    """A wrong criterion: both terms must be bare."""
    return (not occurs(g, u)) and (not occurs(g, v))


def controls():
    out = {}
    h = do_identify(TWO_EMPTY, 0, 1)
    out["twoEmpty_identify_is_one_term"] = h == ONE_TERM
    out["twoEmpty_add_term_restores_exactly"] = (h[0] + 1, h[1]) == TWO_EMPTY
    w = find_witness(TWO_EMPTY, (h[0] + 1, h[1]))
    out["twoEmpty_witness_verified"] = w is not None and verify_restoration(TWO_EMPTY, (2, ()), w)
    out["twoEmpty_search_and_criterion_say_undone"] = (
        undone_by_search(TWO_EMPTY, 0, 1) and undone_by_criterion(TWO_EMPTY, 0, 1))
    out["twoBetween_not_undone_by_either"] = (
        not undone_by_search(TWO_BETWEEN, 0, 1) and not undone_by_criterion(TWO_BETWEEN, 0, 1))
    out["twoBetween_not_exact"] = not exact_undo_by_search(TWO_BETWEEN, 0, 1)
    return out


def negatives():
    """Each entry must be True: the refusal happened."""
    out = {}
    # wrong criterion "both bare" disagrees with the search on ONE_BARE, pair (0, 1)
    out["both_bare_disagrees_on_one_bare_pair01"] = (
        undone_by_search(ONE_BARE, 0, 1) != wrong_both_bare(ONE_BARE, 0, 1))
    # a claimed restoration that is not one up to renaming: identify then add a term on
    # twoBetween gives (2, [r 0 0]), which is not twoBetween under any renaming
    claim = do_identify(TWO_BETWEEN, 0, 1)
    claim = (claim[0] + 1, claim[1])
    out["claimed_restoration_refused_all_renamings"] = (
        find_witness(TWO_BETWEEN, claim) is None
        and not any(verify_restoration(TWO_BETWEEN, claim, list(f))
                    for f in itertools.permutations(range(2))))
    # a witness list that is not a bijection is refused
    out["non_bijection_witness_refused"] = not verify_restoration(TWO_EMPTY, TWO_EMPTY, [0, 0])
    return out


# ------------------------------------------------------------------- the run

def run_checks(expected=EXPECTED):
    t0 = time.time()
    res = census()
    mism = []
    for key, want in expected.items():
        if res.get(key) != want:
            mism.append({"count": key, "expected": want, "got": res.get(key)})
    ctl = controls()
    for key, val in ctl.items():
        if not val:
            mism.append({"control_failed": key})
    neg = negatives()
    for key, val in neg.items():
        if not val:
            mism.append({"negative_not_refused": key})
    out = dict(res)
    out.update({
        "ok": not mism, "mismatches": mism, "label": LABEL, "bound": BOUND,
        "cost_measure": "single changes examined by the search (each followed by a renaming search)",
        "controls": ctl, "negatives": neg, "seconds": round(time.time() - t0, 3),
    })
    return out


def main(argv=None):
    result = run_checks()
    print(json.dumps(result, sort_keys=True))
    print("PASS" if result["ok"] else "FAIL")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
