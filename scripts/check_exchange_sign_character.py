#!/usr/bin/env python3
"""Finite computation: characters of the two-point exchange and relative labels.

Independent of the Lean module: the carriers are rebuilt here as Python tuples and every
map is enumerated, nothing is imported from Lean.

What is computed (exhaustive over the stated finite sets).
 1. Characters. The group C2 = {e, r} with r*r = e, the polarities {+1, -1} with integer
    multiplication. All 4 maps C2 -> {+1, -1}. Those with f(e) = +1 and
    f(g*h) = f(g) f(h) for all g, h: expected exactly the trivial map and the sign map.
    Also counted: maps with f(e) = +1 alone (no multiplicativity). There are 2 as well, the
    same two, so on this carrier the identity law alone fixes the count.
 2. Conditional sign. Among the characters, those with f(r) != +1: expected exactly the
    sign, with f(r) = -1. Nontriviality against injectivity: expected to agree on every
    character. (Over all 4 maps they do not agree: {e: -1, r: -1} is nontrivial and not
    injective. The identity law is what makes them agree.)
 3. Label separation. For each character and each basepoint b in {False, True}, the value
    of x relative to b is f(displacement(b, x)), displacement = r iff b != x. Nontriviality
    against "the value at not b differs from the value at b": expected to agree on all
    2 x 2 cases.
 4. Relative labels. All 4 maps Bool -> {+1, -1} with label(not x) = -label(x): expected
    exactly 2, related by global negation; with label(False) = +1: expected exactly 1.
    The sign read from basepoint False and from basepoint True: both labels, each with
    value +1 at its own basepoint, and they differ by global negation.

Controls. Without the negation clause the two maps that satisfy label(not x) = label(x)
are the constant ones, so the basepoint fixes nothing that relates them by negation. On
three points no fixed-point-free involution exists (0 of 6 permutations), matching
three_involution_has_fixed_point of the Lean module. tests/test_check_exchange_sign_character.py
breaks the group law, the polarity product, the label rule, the displacement and the codomain
one at a time and requires the run to fail.

Label: FINITE_COMPUTATION. This is a finite check on the declared carriers, not a proof of
anything beyond them.
"""
from __future__ import annotations

import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
C2 = ("e", "r")
POL = (1, -1)


def c2_mul(g, h):
    return "e" if g == h else "r"


def maps(domain, codomain):
    for values in itertools.product(codomain, repeat=len(domain)):
        yield dict(zip(domain, values))


def pol_mul(a, b):
    return a * b


def is_character(f):
    return f["e"] == 1 and all(f[c2_mul(g, h)] == pol_mul(f[g], f[h]) for g in C2 for h in C2)


def displacement(base, x):
    return "r" if base != x else "e"


def is_relative_label(label):
    return all(label[not x] == -label[x] for x in (False, True))


def run_checks():
    all_maps = list(maps(C2, POL))
    chars = [f for f in all_maps if is_character(f)]
    unit_only = [f for f in all_maps if f["e"] == 1]
    trivial = {"e": 1, "r": 1}
    sign = {"e": 1, "r": -1}
    nontrivial = [f for f in chars if f["r"] != 1]
    nontriv_iff_injective = all((f["r"] != 1) == (f["r"] != f["e"]) for f in chars)
    separation_agrees = all(
        (f["r"] != 1) == (f[displacement(b, not b)] != f[displacement(b, b)])
        for f in chars for b in (False, True))
    labels = [lab for lab in maps((False, True), POL) if is_relative_label(lab)]
    based = [lab for lab in labels if lab[False] == 1]
    sign_from = {b: {x: sign[displacement(b, x)] for x in (False, True)} for b in (False, True)}
    flip = all(sign_from[False][x] == -sign_from[True][x] for x in (False, True))
    no_neg = [lab for lab in maps((False, True), POL)
              if all(lab[not x] == lab[x] for x in (False, True))]
    three = list(range(3))
    free_invols_on_three = [
        p for p in itertools.permutations(three)
        if all(p[p[i]] == i for i in three) and all(p[i] != i for i in three)]
    counts = {
        "maps": len(all_maps),
        "characters": len(chars),
        "unit_law_only": len(unit_only),
        "nontrivial_characters": len(nontrivial),
        "relative_labels": len(labels),
        "relative_labels_after_basepoint": len(based),
        "labels_without_negation": len(no_neg),
        "free_involutions_on_three": len(free_invols_on_three),
    }
    expected = {"maps": 4, "characters": 2, "unit_law_only": 2, "nontrivial_characters": 1,
                "relative_labels": 2, "relative_labels_after_basepoint": 1,
                "labels_without_negation": 2, "free_involutions_on_three": 0}
    checks = {
        "characters_are_trivial_and_sign": sorted(map(str, chars)) == sorted(map(str, [trivial, sign])),
        "unit_law_gives_the_same_two": sorted(map(str, unit_only)) == sorted(map(str, chars)),
        "nontrivial_is_the_sign": nontrivial == [sign],
        "nontrivial_iff_injective": nontriv_iff_injective,
        "nontrivial_iff_labels_separate": separation_agrees,
        "labels_related_by_negation": len(labels) == 2 and all(
            labels[0][x] == -labels[1][x] for x in (False, True)),
        "sign_labels_from_both_basepoints": all(is_relative_label(sign_from[b]) for b in (False, True)),
        "sign_positive_at_its_basepoint": all(sign_from[b][b] == 1 for b in (False, True)),
        "basepoint_flip_is_global_negation": flip,
        "labels_without_negation_are_constant": all(lab[False] == lab[True] for lab in no_neg),
    }
    mismatches = [{"count": k, "expected": expected[k], "got": v}
                  for k, v in sorted(counts.items()) if expected[k] != v]
    mismatches += [{"check": k, "got": v} for k, v in sorted(checks.items()) if not v]
    res = {"ok": not mismatches, "label": LABEL, "mismatches": mismatches}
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
