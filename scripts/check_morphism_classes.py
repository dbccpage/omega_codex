#!/usr/bin/env python3
"""Finite computation: which classes of maps leave a two-element candidate initial.

Independent of the Lean module WitnessedDifference.MorphismClasses: candidates, objects,
maps and the five conditions are rebuilt here as Python tuples and sets, everything on the
stated finite sets is enumerated, and nothing is imported from Lean or from the legacy
sweep of 19L57G1 (research/s9_obligations/morphism_classes.py), which used carriers up to
4 and its own data layout.

Declared setting.
  Candidate: a relation r0 on {0, 1} with two points (a0, b0) and (a0, b0) in r0.
             16 relations, 4 pointings, 32 candidates.
  Object:    a relation r on {0..n-1}, n = 1, 2, 3, with two points (a, b) and (a, b) in r.
             Primary class: all of them. Secondary class: those with no loop.
  Map:       any function {0, 1} -> {0..n-1}.
  Menu:      P  f(a0) = a and f(b0) = b
             E  (x, y) in r0 implies (f x, f y) in r
             NE (x, y) not in r0 implies (f x, f y) not in r
             I  f injective
             S  f surjective
  Class:     a subset of the menu, 32 classes.
  Initial:   a candidate is initial for a class over an object class when every object of
             that class, at every carrier size up to the bound, has exactly one map from the
             candidate satisfying every condition of the class.

What is computed.
 1. Object counts per carrier size, primary and secondary.
 2. For every candidate and class, whether the candidate is initial, over each object class.
    For the secondary class only candidates with no loop are asked, as in the Lean
    statement AdmitsSecondary.
 3. The set of classes with at least one initial candidate. Expected, primary:
    {P}, {P,E}, {P,NE}. Expected, secondary: those three and the same with I added.
 4. The initial candidates of the classes named in the Lean per-class statements:
    {P}: the 16 candidates pointed at two distinct points (2 pointings, 8 relations each); {P,E}: the 2 candidates with
    exactly the designated pair, pointed at distinct points; {P,NE}: the 2 full candidates
    pointed at distinct points; {P,E,NE}: none.
 5. Cell counts: 1024 primary cells (32 classes x 32 candidates) and the number initial;
    for the secondary class 32 classes x 4 loop-free candidates (the one-edge relation in
    each direction with its pointing, and the two-edge relation with both pointings).
    Expected initial cells: primary 16 + 2 + 2 = 20; secondary 4 + 4 for {P}, {P,I} and
    2 each for {P,E}, {P,E,I}, {P,NE}, {P,NE,I}, 16 in all.

Scope: bounded enumeration at carrier size at most 3. Initiality quantifies over all
objects, so a positive cell here is "initial up to the bound" only; the Lean module carries
the statements on every carrier. A negative cell here is a real countermodel. The agreement
of item 3 with the Lean classification at this bound is a regression check, not a proof.
Label FINITE_COMPUTATION.
"""
from __future__ import annotations

import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
MAX_CARRIER = 3
MENU = ("P", "E", "NE", "I", "S")


def relations(n):
    pairs = [(x, y) for x in range(n) for y in range(n)]
    for bits in itertools.product((False, True), repeat=len(pairs)):
        yield frozenset(p for p, keep in zip(pairs, bits) if keep)


def has_loop(rel):
    return any(x == y for x, y in rel)


def candidates():
    """All (r0, a0, b0) on two points with the designated pair asserted."""
    return [(r0, a0, b0) for r0 in relations(2) for a0 in range(2) for b0 in range(2)
            if (a0, b0) in r0]


def objects(n, irreflexive):
    """All (n, r, a, b) on n points with the designated pair asserted."""
    return [(n, r, a, b) for r in relations(n) for a in range(n) for b in range(n)
            if (a, b) in r and not (irreflexive and has_loop(r))]


def classes():
    out = []
    for size in range(len(MENU) + 1):
        out.extend(frozenset(c) for c in itertools.combinations(MENU, size))
    return out


def holds(cond, cand, obj, f):
    """One menu condition for the map f (a pair of values) from cand to obj."""
    r0, a0, b0 = cand
    n, r, a, b = obj
    if cond == "P":
        return f[a0] == a and f[b0] == b
    if cond == "E":
        return all((f[x], f[y]) in r for x, y in r0)
    if cond == "NE":
        return all((f[x], f[y]) not in r
                   for x in range(2) for y in range(2) if (x, y) not in r0)
    if cond == "I":
        return f[0] != f[1]
    if cond == "S":
        return set(f) == set(range(n))
    raise ValueError(cond)


def satisfied(cand, obj, f):
    return frozenset(c for c in MENU if holds(c, cand, obj, f))


def initial_table(cands, objs, all_classes):
    """(candidate index, class) -> True when every object has exactly one class map."""
    table = {(i, c): True for i in range(len(cands)) for c in all_classes}
    for i, cand in enumerate(cands):
        for obj in objs:
            n = obj[0]
            flags = [satisfied(cand, obj, f) for f in itertools.product(range(n), repeat=2)]
            for c in all_classes:
                if table[(i, c)] and sum(1 for s in flags if c <= s) != 1:
                    table[(i, c)] = False
    return table


def class_name(c):
    return "{" + ",".join(m for m in MENU if m in c) + "}"


def run_checks():
    cands = candidates()
    all_classes = classes()
    primary = [o for n in range(1, MAX_CARRIER + 1) for o in objects(n, False)]
    secondary = [o for n in range(1, MAX_CARRIER + 1) for o in objects(n, True)]
    loop_free = [i for i, c in enumerate(cands) if not has_loop(c[0])]

    t1 = initial_table(cands, primary, all_classes)
    t2 = initial_table(cands, secondary, all_classes)

    admit1 = sorted(class_name(c) for c in all_classes
                    if any(t1[(i, c)] for i in range(len(cands))))
    admit2 = sorted(class_name(c) for c in all_classes
                    if any(t2[(i, c)] for i in loop_free))

    def initial_for(names, table, pool):
        c = frozenset(names)
        return [cands[i] for i in pool if table[(i, c)]]

    everyone = range(len(cands))
    distinct = [c for c in cands if c[1] != c[2]]
    init_p = initial_for(("P",), t1, everyone)
    init_pe = initial_for(("P", "E"), t1, everyone)
    init_pne = initial_for(("P", "NE"), t1, everyone)
    init_pene = initial_for(("P", "E", "NE"), t1, everyone)
    full = frozenset((x, y) for x in range(2) for y in range(2))

    counts = {
        "candidates": len(cands),
        "classes": len(all_classes),
        "primary_objects": len(primary),
        "secondary_objects": len(secondary),
        "loop_free_candidates": len(loop_free),
        "primary_cells": len(t1),
        "primary_initial_cells": sum(1 for v in t1.values() if v),
        "secondary_initial_cells": sum(1 for (i, _), v in t2.items() if v and i in loop_free),
        "initial_for_P": len(init_p),
        "initial_for_P_E": len(init_pe),
        "initial_for_P_NE": len(init_pne),
        "initial_for_P_E_NE": len(init_pene),
    }
    expected = {
        "candidates": 32,
        "classes": 32,
        "primary_objects": 1 + 32 + 2304,
        "secondary_objects": 0 + 4 + 192,
        "loop_free_candidates": 4,
        "primary_cells": 1024,
        "primary_initial_cells": 16 + 2 + 2,
        "secondary_initial_cells": 4 + 4 + 2 + 2 + 2 + 2,
        "initial_for_P": 16,
        "initial_for_P_E": 2,
        "initial_for_P_NE": 2,
        "initial_for_P_E_NE": 0,
    }
    checks = {
        "primary_admitting_classes": admit1 == sorted(["{P}", "{P,E}", "{P,NE}"]),
        "secondary_admitting_classes": admit2 == sorted(
            ["{P}", "{P,E}", "{P,NE}", "{P,I}", "{P,E,I}", "{P,NE,I}"]),
        "P_initial_are_the_distinctly_pointed": sorted(init_p, key=repr) == sorted(
            distinct, key=repr),
        "P_E_initial_have_only_the_designated_pair": all(
            c[0] == frozenset({(c[1], c[2])}) and c[1] != c[2] for c in init_pe),
        "P_NE_initial_are_full": all(c[0] == full and c[1] != c[2] for c in init_pne),
    }
    mismatches = [{"count": k, "expected": expected[k], "got": v}
                  for k, v in sorted(counts.items()) if expected[k] != v]
    mismatches += [{"check": k, "got": v} for k, v in sorted(checks.items()) if not v]
    res = {"ok": not mismatches, "label": LABEL, "mismatches": mismatches,
           "max_carrier": MAX_CARRIER,
           "primary_admitting": admit1, "secondary_admitting": admit2}
    res.update(counts)
    res.update(checks)
    return res


def main(argv=None):
    res = run_checks()
    print(json.dumps(res, sort_keys=True))
    print("PASS" if res["ok"] else "FAIL")
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
