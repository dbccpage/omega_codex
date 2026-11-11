#!/usr/bin/env python3
"""Finite computation: two readings of an obstructed change on a one-relation change
system (M1 local cause, M2 outcome), the refuse and perform closures, and the
written-versus-class census.

What is computed, on which objects.
- A STATE has n terms numbered 0..n-1, a set of asserted ordered pairs (x, y) (one
  relation, loops (x, x) allowed), and either no names or two names a, b carried by
  terms (one term may carry both). Two states are the same CLASS when a renumbering of
  the terms (carrying the names along) maps one to the other; two states are the same
  WRITING only when equal as numbered.
- A CHANGE is one of: identify terms x < y (the merged term is numbered x, later terms
  move down by one); remove an asserted pair; add a term (no pair); add a pair that is
  not yet asserted (a loop included).
- M1 (local cause): adding (x, x) is obstructed; identifying x, y is obstructed when
  (x, y) or (y, x) is asserted; nothing else is. M2 (outcome): the change is obstructed
  when the resulting state asserts some loop. The two are implemented by separate code
  paths (M1 reads the state; M2 performs the change and inspects the result).
- Census 1: every labelled state with 1 to 3 terms, under both name conventions (no
  names; every placement of a, b), loop-free ones separately from the rest. M1 and M2
  are compared on every change of every state. Counts: states examined, changes
  examined, disagreements on loop-free states, disagreements on states with a loop.
- Census 2: the A-replace closure (an obstructed change is refused and changes nothing)
  and the A-perform closure (an obstructed change is performed, its outcome entered),
  breadth first from the given state "a r b asserted, terms a and b" (with and without
  "b r a" asserted, with names kept and with names forgotten), classes merged at each
  step, outcomes with more than the term bound not entered, results first reached in
  the last round not expanded. Counts: results per run and summed, the term-bound exits
  and the round-bound unexpanded results, and whether the two beginnings "given plus
  a r a" and "given plus b r b" are reached.
- Census 3: the written closure (A-replace, no merging of writings, 12 rounds): the
  number of written results, the number of classes they fall in, the number of classes
  reached by two or more writings, and orbit size times stabilizer size = n! on every
  reached writing. The count 137 is the written results of ONE run (names kept), and 109
  is the number of classes among them; 69 and 20 are the same two numbers for names
  forgotten. They are not sums over runs.
- Second computation for the class closures (it shares the helper functions closure,
  changes_of, m1, perform and canon with the first, so it is a different computation, not
  a separate code path): the class depth of every result of
  the closure (class merged at each step) is recomputed as the least written depth over
  the writings of that class, from the written closure (no merging) cut at the same
  rounds; the two results are compared and the number of disagreements is reported.

Source: H3V7N5QF at revision e38945d146faaa2c60dcae96cb6b6c6c5123bf38, paths
code/seventeenth/explore.py, code/seventeenth/loop.py, code/seventeenth/evidence.py,
evidence/seventeenth/summary.json, code/eighteenth/writing.py,
code/eighteenth/explore.py, code/eighteenth/evidence.py,
evidence/eighteenth/summary.json, and the base files code/xry/state.py and
code/xry/changes.py for the definition of state and change. The code here is written
anew from what those files compute.

Bound: at most 3 terms; closures at 6 rounds (A-replace and A-perform census) and at
12 rounds (written census); census 1 over all labelled states with 1 to 3 terms. These
are the legacy bounds; no bound was reduced.

Cost measure: (state, change) pairs examined in the first census (M1/M2 on every labelled
state) and in the breadth-first closures (class, written and control closures), reported
as "cost". Canonical-form, orbit-stabilizer, labelled-state enumeration and depth-table
verification work is not counted, so the number is not a bound on the running time.

A pass shows: at this bound, M1 and M2 agree on every change of every loop-free state
with at most 3 terms and disagree on some changes of states that have a loop (and
M1 implies M2 everywhere); the A-replace and A-perform closures have the reported
result counts; the written closures have the reported counts of writings and classes;
the class closure agrees with the least written depth; orbit size times stabilizer
size equals n! on every reached writing; the negative cases are refused.
A pass does not show: anything about more than 3 terms or more rounds, any general
statement about the change system, the agreement of the legacy base cost formula with
the closures (not recomputed here), or the legacy frontier strings themselves (only
their two counts are compared).

Lean module used: WitnessedDifference.ObstructionReadings (DER-95). Its state is a
listing of terms and pairs with names a, b always present; here terms are numbered
0..n-1, pairs are a set, and names may be absent (the legacy "names forgotten"
reading). Instantiated theorems: hasXrx_iff_not_loopFree (loop-free means no loop),
m1_imp_m2 (M1 implies M2 on every examined change), m1_iff_m2_of_loopFree (census 1,
loop-free states), loopy_disagree (the loopy witness, control and negative case),
Reach17.loopFree and no_xrx_unobstructed (no A-replace result has a loop),
refusal_does_not_enter and perform_first_givenA (the given state under A-replace and
A-perform; the one-term state is checked at depth 2 in both closures, names kept),
identify_given_eq (identifying a and b in each of the two given states gives one term
with a loop). Related, not instantiated: rename_commutes (renaming commutes with the
changes); the equality of class depth and least written depth is a finite check of its
own with no Lean statement. The counts 201, 1188, 137, 109, 69, 20 and the
orbit-stabilizer count have no Lean statement; they are finite computations only.

Legacy numbers. Reproduced from the legacy summaries: 201 and 1188 (per run too), 874
term-bound exits, 400 round-bound unexpanded results, the two loop beginnings reached
only under A-perform, 137/109/28 and 69/20/15, orbit x stabilizer = n! on every reached
writing. New counts, not legacy numbers: 662, 8444, 4542, 58604, 40717 and 129; the
legacy M1/M2 comparison ran on the states reached by the A-replace closures plus a
loopy witness, while census 1 here covers all labelled states with 1 to 3 terms. Legacy
checks not reproduced: remove_first_differs, refusal_changes_something, the base cost
formula agreement, the frontier strings and the letter-supply values.

AuthorityEffect: None; finite integer check.
"""
from __future__ import annotations

import itertools
import json
import sys
from math import factorial

LABEL = "FINITE_COMPUTATION"
TERM_BOUND = 3
ROUNDS_CLASS = 6
ROUNDS_WRITTEN = 12
BOUND = (
    "at most 3 terms; class closures 6 rounds, written closures 12 rounds; "
    "M1/M2 census over all labelled states with 1 to 3 terms"
)

# A state is (n, pairs, names): pairs a sorted tuple of (x, y); names None or (a, b).
IDENTIFY, REMOVE, ADD_TERM, ADD_PAIR = "identify", "remove", "add_term", "add_pair"

COST = [0]


def tick(k: int = 1) -> None:
    COST[0] += k


def make(n, pairs, names=None):
    return (n, tuple(sorted(set(pairs))), names)


def given(bra: bool, names_kept: bool):
    pairs = [(0, 1), (1, 0)] if bra else [(0, 1)]
    return make(2, pairs, (0, 1) if names_kept else None)


def has_loop(state) -> bool:
    return any(x == y for x, y in state[1])


def changes_of(state):
    n, pairs, _ = state
    out = [(IDENTIFY, x, y) for x in range(n) for y in range(x + 1, n)]
    out += [(REMOVE, x, y) for x, y in pairs]
    out.append((ADD_TERM, -1, -1))
    out += [(ADD_PAIR, x, y) for x in range(n) for y in range(n) if (x, y) not in pairs]
    return out


def perform(state, ch):
    n, pairs, names = state
    kind, x, y = ch
    if kind == ADD_TERM:
        return make(n + 1, pairs, names)
    if kind == REMOVE:
        return make(n, [p for p in pairs if p != (x, y)], names)
    if kind == ADD_PAIR:
        return make(n, list(pairs) + [(x, y)], names)
    move = [x if t == y else (t - 1 if t > y else t) for t in range(n)]
    new_names = None if names is None else (move[names[0]], move[names[1]])
    return make(n - 1, [(move[u], move[v]) for u, v in pairs], new_names)


def m1(state, ch) -> bool:
    """Local cause: read from the state and the change, without performing it."""
    kind, x, y = ch
    pairs = state[1]
    if kind == ADD_PAIR:
        return x == y
    if kind == IDENTIFY:
        return (x, y) in pairs or (y, x) in pairs
    return False


def m2(state, ch) -> bool:
    """Outcome: perform the change and look for a loop."""
    return has_loop(perform(state, ch))


def m3_wrong(state, ch) -> bool:
    """A wrong reading (negative case): an identification counts only when (x, y) is
    asserted in that direction."""
    kind, x, y = ch
    if kind == IDENTIFY:
        return (x, y) in state[1]
    return m1(state, ch)


_CANON = {}


def canon(state):
    hit = _CANON.get(state)
    if hit is not None:
        return hit
    n, pairs, names = state
    best = None
    for p in itertools.permutations(range(n)):
        cand = (
            tuple(sorted((p[x], p[y]) for x, y in pairs)),
            None if names is None else (p[names[0]], p[names[1]]),
        )
        key = (cand[0], (-1, -1) if cand[1] is None else cand[1])
        if best is None or key < best[0]:
            best = (key, cand)
    out = (n, best[1][0], best[1][1])
    _CANON[state] = out
    return out


def orbit_and_stabilizer(state):
    n, pairs, names = state
    images = set()
    fixing = 0
    for p in itertools.permutations(range(n)):
        img = make(
            n,
            [(p[x], p[y]) for x, y in pairs],
            None if names is None else (p[names[0]], p[names[1]]),
        )
        images.add(img)
        if img == state:
            fixing += 1
    return len(images), fixing


# ------------------------------------------------------------ census 1

def labelled_states(n: int, with_loops: bool, names_kept: bool):
    cells = [(x, y) for x in range(n) for y in range(n) if with_loops or x != y]
    name_sets = [(a, b) for a in range(n) for b in range(n)] if names_kept else [None]
    for bits in range(1 << len(cells)):
        pairs = [c for i, c in enumerate(cells) if bits >> i & 1]
        for nm in name_sets:
            yield make(n, pairs, nm)


def readings_census(max_terms: int = TERM_BOUND, second=m2):
    """M1 against a second reading (M2 by default) on every change of every labelled
    state with 1..max_terms terms."""
    out = {
        "states_loopfree": 0, "changes_loopfree": 0, "disagree_loopfree": 0,
        "states_loopy": 0, "changes_loopy": 0, "disagree_loopy": 0,
        "m1_without_m2": 0, "classes_loopfree": 0,
    }
    classes = set()
    for names_kept in (False, True):
        for n in range(1, max_terms + 1):
            for state in labelled_states(n, True, names_kept):
                loopy = has_loop(state)
                tag = "loopy" if loopy else "loopfree"
                out["states_" + tag] += 1
                if not loopy:
                    classes.add(canon(state))
                for ch in changes_of(state):
                    tick()
                    a, b = m1(state, ch), second(state, ch)
                    out["changes_" + tag] += 1
                    if a != b:
                        out["disagree_" + tag] += 1
                    if a and not b:
                        out["m1_without_m2"] += 1
    out["classes_loopfree"] = len(classes)
    return out


# ------------------------------------------------------------ census 2 and 3

def closure(start, bound, rounds, enter_obstructed, merge_writings):
    """Breadth-first closure. Returns (depth, term_exits, unexpanded)."""
    norm = canon if merge_writings else (lambda s: s)
    root = norm(start)
    depth = {root: 0}
    wave = [root]
    term_exits = set()
    for rnd in range(1, rounds + 1):
        found = []
        for state in wave:
            for ch in changes_of(state):
                tick()
                blocked = m1(state, ch)
                if blocked and not enter_obstructed:
                    continue
                out = perform(state, ch)
                if out[0] > bound:
                    term_exits.add((state, ch))
                    continue
                key = norm(out)
                if key not in depth:
                    depth[key] = rnd
                    found.append(key)
        wave = found
    return depth, len(term_exits), len(wave)


def class_depth_from_writings(written_depth):
    best = {}
    for state, d in written_depth.items():
        c = canon(state)
        if c not in best or d < best[c]:
            best[c] = d
    return best


def loop_beginnings(bra: bool, names_kept: bool):
    base = [(0, 1), (1, 0)] if bra else [(0, 1)]
    names = (0, 1) if names_kept else None
    return [canon(make(2, base + [(k, k)], names)) for k in (0, 1)]


def class_census():
    runs = []
    for bra in (False, True):
        for names_kept in (False, True):
            start = given(bra, names_kept)
            rep, rep_exit, rep_un = closure(start, TERM_BOUND, ROUNDS_CLASS, False, True)
            per, per_exit, per_un = closure(start, TERM_BOUND, ROUNDS_CLASS, True, True)
            begin = loop_beginnings(bra, names_kept)
            runs.append({
                "bra": bra, "names_kept": names_kept,
                "replace": len(rep), "perform": len(per),
                "replace_exits": rep_exit, "perform_exits": per_exit,
                "replace_unexpanded": rep_un, "perform_unexpanded": per_un,
                "replace_has_loop": sum(1 for s in rep if has_loop(s)),
                "begin_in_replace": sum(1 for b in begin if b in rep),
                "begin_in_perform": sum(1 for b in begin if b in per),
                "replace_depth": rep, "perform_depth": per, "start": start,
            })
    return runs


def second_path_disagreements(runs) -> int:
    """Class depth from the unmerged closure cut at the same rounds, against the merged one."""
    bad = 0
    for run in runs:
        for key, reading in (("replace_depth", False), ("perform_depth", True)):
            wd, _, _ = closure(run["start"], TERM_BOUND, ROUNDS_CLASS, reading, False)
            from_writings = class_depth_from_writings(wd)
            merged = run[key]
            for c in set(from_writings) | set(merged):
                if from_writings.get(c) != merged.get(c):
                    bad += 1
    return bad


def written_census():
    out = []
    for names_kept in (True, False):
        start = given(False, names_kept)
        wd, _, _ = closure(start, TERM_BOUND, ROUNDS_WRITTEN, False, False)
        classes = {}
        for s in wd:
            classes.setdefault(canon(s), []).append(s)
        bad_orbit = 0
        for s in wd:
            orbit, stab = orbit_and_stabilizer(s)
            if orbit * stab != factorial(s[0]):
                bad_orbit += 1
        out.append({
            "names_kept": names_kept, "written": len(wd), "classes": len(classes),
            "split_classes": sum(1 for m in classes.values() if len(m) > 1),
            "orbit_failures": bad_orbit,
        })
    return out


# ------------------------------------------------------------ verifier and controls

def verify_closure(depth, start, bound, rounds, enter_obstructed, merged=True) -> bool:
    """Re-check a depth table: every non-root state has a one-change predecessor one
    round earlier, and every eligible successor of a state expanded in rounds is in
    the table at depth at most one more."""
    norm = canon if merged else (lambda s: s)
    if depth.get(norm(start)) != 0:
        return False
    for state, d in depth.items():
        if d > 0:
            if not any(
                depth.get(s) == d - 1
                and any(
                    (enter_obstructed or not m1(s, ch))
                    and perform(s, ch)[0] <= bound
                    and norm(perform(s, ch)) == state
                    for ch in changes_of(s)
                )
                for s in depth
            ):
                return False
        if d < rounds:
            for ch in changes_of(state):
                if (enter_obstructed or not m1(state, ch)) and perform(state, ch)[0] <= bound:
                    succ = norm(perform(state, ch))
                    if succ not in depth or depth[succ] > d + 1:
                        return False
    return True


def controls():
    res = {}
    g = given(False, True)
    # by hand: identify a,b is obstructed (a r b asserted) and gives one term with a loop
    ident, addloop, addterm = (IDENTIFY, 0, 1), (ADD_PAIR, 0, 0), (ADD_TERM, -1, -1)
    res["hand_identify"] = m1(g, ident) and m2(g, ident) and perform(g, ident) == make(1, [(0, 0)], (0, 0))
    res["hand_add_loop"] = m1(g, addloop) and m2(g, addloop)
    res["hand_add_term"] = (not m1(g, addterm)) and (not m2(g, addterm))
    # by hand at 2 terms, 1 round: A-replace reaches the given state, "a r b" removed,
    # and "b r a" added (3 results); A-perform adds one term, the identification, and
    # the two loops (3 more)
    rep, _, _ = closure(g, 2, 1, False, True)
    per, _, _ = closure(g, 2, 1, True, True)
    res["hand_replace_3"] = len(rep) == 3 and verify_closure(rep, g, 2, 1, False)
    res["hand_perform_6"] = len(per) == 6 and verify_closure(per, g, 2, 1, True)
    # the loopy witness: terms 0,1,2; loop (0,0); identify 1,2 is allowed by M1, not by M2
    loopy = make(3, [(0, 0)], (0, 1))
    res["loopy_witness_disagrees"] = (not m1(loopy, (IDENTIFY, 1, 2))) and m2(loopy, (IDENTIFY, 1, 2))
    return res


def negative_cases():
    """Each entry is True when the refusal happens (the bad object is rejected)."""
    res = {}
    # wrong reading m3 must disagree with m2 on a named loop-free instance
    inst = make(2, [(1, 0)], None)
    res["wrong_reading_disagrees"] = m3_wrong(inst, (IDENTIFY, 0, 1)) != m2(inst, (IDENTIFY, 0, 1))
    # a corrupted depth table (a state given a depth that skips a round) fails the verifier
    g = given(False, True)
    rep, _, _ = closure(g, 2, 2, False, True)
    bad = dict(rep)
    victim = next(s for s, d in bad.items() if d == 1)
    bad[victim] = 2
    res["corrupted_depth_refused"] = not verify_closure(bad, g, 2, 2, False)
    # the census comparison itself, with the wrong reading in place of M2 on states with
    # at most 2 terms, must report a disagreement on loop-free states (cost not counted)
    saved = COST[0]
    wrong = readings_census(2, second=m3_wrong)
    COST[0] = saved
    res["census_refuses_wrong_reading"] = wrong["disagree_loopfree"] > 0
    return res


EXPECTED = {
    "m1m2_states_loopfree": 662,
    "m1m2_changes_loopfree": 8444,
    "m1m2_disagree_loopfree": 0,
    "m1m2_classes_loopfree": 129,
    "m1m2_states_loopy": 4542,
    "m1m2_changes_loopy": 58604,
    "m1m2_disagree_loopy": 40717,
    "m1_without_m2": 0,
    "replace_total": 201,
    "perform_total": 1188,
    "replace_by_run": [20, 85, 20, 76],
    "perform_by_run": [105, 486, 111, 486],
    "replace_has_loop": 0,
    "begin_in_replace": 0,
    "begin_in_perform": 8,
    "term_exits": 874,
    "round_unexpanded": 400,
    "class_vs_written_disagreements": 0,
    "written_named": 137,
    "classes_named": 109,
    "split_classes_named": 28,
    "written_nameless": 69,
    "classes_nameless": 20,
    "split_classes_nameless": 15,
    "orbit_stabilizer_failures": 0,
    "orbit_stabilizer_states_checked": 206,
    "oneterm_depth_replace": 2,
    "oneterm_depth_perform": 2,
    "identify_both_givens": True,
}


def collect():
    COST[0] = 0
    ctrl = controls()
    neg = negative_cases()
    r1 = readings_census()
    runs = class_census()
    second = second_path_disagreements(runs)
    wr = written_census()
    one_term = canon(make(1, [], (0, 0)))
    named_run = next(r for r in runs if not r["bra"] and r["names_kept"])
    both = all(
        perform(given(b, True), (IDENTIFY, 0, 1)) == make(1, [(0, 0)], (0, 0))
        for b in (False, True)
    )
    named = next(w for w in wr if w["names_kept"])
    nameless = next(w for w in wr if not w["names_kept"])
    counts = {
        "m1m2_states_loopfree": r1["states_loopfree"],
        "m1m2_changes_loopfree": r1["changes_loopfree"],
        "m1m2_disagree_loopfree": r1["disagree_loopfree"],
        "m1m2_classes_loopfree": r1["classes_loopfree"],
        "m1m2_states_loopy": r1["states_loopy"],
        "m1m2_changes_loopy": r1["changes_loopy"],
        "m1m2_disagree_loopy": r1["disagree_loopy"],
        "m1_without_m2": r1["m1_without_m2"],
        "replace_total": sum(r["replace"] for r in runs),
        "perform_total": sum(r["perform"] for r in runs),
        "replace_by_run": [r["replace"] for r in runs],
        "perform_by_run": [r["perform"] for r in runs],
        "replace_has_loop": sum(r["replace_has_loop"] for r in runs),
        "begin_in_replace": sum(r["begin_in_replace"] for r in runs),
        "begin_in_perform": sum(r["begin_in_perform"] for r in runs),
        "term_exits": sum(r["replace_exits"] + r["perform_exits"] for r in runs),
        "round_unexpanded": sum(r["replace_unexpanded"] + r["perform_unexpanded"] for r in runs),
        "class_vs_written_disagreements": second,
        "written_named": named["written"],
        "classes_named": named["classes"],
        "split_classes_named": named["split_classes"],
        "written_nameless": nameless["written"],
        "classes_nameless": nameless["classes"],
        "split_classes_nameless": nameless["split_classes"],
        "orbit_stabilizer_failures": named["orbit_failures"] + nameless["orbit_failures"],
        "orbit_stabilizer_states_checked": named["written"] + nameless["written"],
        "oneterm_depth_replace": named_run["replace_depth"].get(one_term),
        "oneterm_depth_perform": named_run["perform_depth"].get(one_term),
        "identify_both_givens": both,
    }
    return counts, ctrl, neg


def run_checks(expected=None):
    expected = EXPECTED if expected is None else expected
    counts, ctrl, neg = collect()
    mismatches = []
    for k, v in expected.items():
        if counts.get(k) != v:
            mismatches.append({"count": k, "expected": v, "got": counts.get(k)})
    for k, v in ctrl.items():
        if not v:
            mismatches.append({"control": k, "expected": True, "got": v})
    for k, v in neg.items():
        if not v:
            mismatches.append({"negative_case_not_refused": k})
    return {
        "ok": not mismatches, "mismatches": mismatches, "label": LABEL, "bound": BOUND,
        "cost": COST[0], "counts": counts, "controls": ctrl, "negative_cases": neg,
    }


def main(argv=None) -> int:
    result = run_checks()
    print(json.dumps(result, sort_keys=True))
    print(f"{LABEL} bound: {BOUND}")
    print("PASS" if result["ok"] else "FAIL")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
