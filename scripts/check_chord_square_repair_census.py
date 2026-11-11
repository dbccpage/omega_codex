#!/usr/bin/env python3
"""Finite computation: sections, outer-blind countermodel, gauge classes and repair price
of the chord square over Z_N for N in {2, 3, 4}.

What is computed. Objects: four vertices v0..v3, five arrows in the order e01, e13, e32,
e20, e03 (the outer cycle v0 v1 v3 v2 plus the chord v0 v3), a value in Z_N on each arrow
(N^5 assignments for each N). Two faces: T1 = v0 v1 v3 (face sum w01 + w13 - w03) and
T2 = v0 v3 v2 (face sum w03 + w32 + w20); outer sum = w01 + w13 + w32 + w20.
A section (potential) is a labelling theta of the vertices with w_e = theta(head) -
theta(tail) on every arrow (arrow e01 runs v0 to v1, e13 v1 to v3, e32 v3 to v2, e20 v2 to
v0, e03 v0 to v3).
 1. Section existence by brute force over all N^4 labellings, against the two-face
    flatness test; the number of disagreements is reported.
 2. The outer-blind criterion "outer sum is zero" against the brute-force search: count of
    assignments where it is wrong, and the smallest one (lexicographic on the arrow order).
 3. Gauge classes: orbits of assignments under w -> w + d0(theta), by union-find on the
    four unit relabellings, against the invariant (T1 sum, T2 sum); class count and sizes.
 4. Repair price. Task: reach an assignment that has a section. Comparison class: all
    assignments over the same Z_N on the same five arrows. Cost measure: number of arrows
    whose value changes (Hamming distance, the support of the difference). Computed by
    exhaustive search over all N^5 targets, against the closed rule (0 if both face sums
    vanish; 1 if one vanishes or they are opposite; else 2); distribution per N.
 Negative cases: the outer-blind criterion must disagree with the search on the named
 smallest assignment; a claimed one-arrow repair of a price-2 assignment is refused.

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
research/natural_sections/two_complex.py, research/natural_sections/quotient_mass.py,
research/natural_sections/run_two_complex.py, research/natural_sections/run_quotient_mass.py,
research/natural_sections/receipts/two_complex.json,
research/natural_sections/receipts/quotient_mass.json. The code here is written anew.

Bound: N in {2, 3, 4}; all N^5 assignments (32, 243, 1024), all N^4 labellings per
assignment, all N^5 repair targets per assignment. Legacy circular-mass numbers
(quotient_mass receipt, circ_* fields) are not recomputed.

Cost measure: "work units" = labelling checks + assignment-target comparisons performed
(a count of loop steps, reported in "cost"); it is not a bound on work for other N.

A pass shows: at N = 2, 3, 4 the counts below, zero disagreements between the search and
the flatness test, the named outer-blind assignments, N^2 classes of size N^3, and the
price distribution. A pass does not show: anything for N > 4 or for other groups, any
general statement about the price, or anything about other cost measures.

Lean module: WitnessedDifference.ChordSquareRepairPrice (DAG node DER-133). Same edge
order, orientations, faces and chord (e03). Differences: the Lean module works over any
group structure with a hop-based phase family and defines the price over gauge repairs
w - d0 theta; here the group is Z_N, a section is a potential, and the price is over all
N^5 targets (the same set, since a flat assignment is a coboundary). Theorems whose
statements these counts instantiate at the finite bound: section_iff_faces_flat,
outer_flux_eq_sum, outer_zero_but_obstructed, repair_mass_zero_iff_faces_flat,
repair_mass_zero_iff_section, repair_mass_le_one_iff, repair_mass_le_two,
z3_outer_zero_obstructed, z3_price_zero_exact, z3_price_one_exact, z3_price_two_exact.

AuthorityEffect: None; finite integer check. Arithmetic is int only.
"""
from __future__ import annotations

import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
MODULI = (2, 3, 4)
BOUND = "N in {2,3,4}; all N^5 assignments, N^4 labellings, N^5 targets each"
ARROWS = ((0, 1), (1, 3), (3, 2), (2, 0), (0, 3))  # e01 e13 e32 e20 e03 as (tail, head)

EXPECTED = {
    "n2_total": 32, "n3_total": 243, "n4_total": 1024,
    "n2_sections": 8, "n3_sections": 27, "n4_sections": 64,
    "n2_search_vs_flat_disagreements": 0, "n3_search_vs_flat_disagreements": 0,
    "n4_search_vs_flat_disagreements": 0,
    "n2_outer_zero": 16, "n3_outer_zero": 81, "n4_outer_zero": 256,
    "n2_outer_blind_wrong": 8, "n3_outer_blind_wrong": 54, "n4_outer_blind_wrong": 192,
    "n2_smallest_outer_blind": [0, 0, 0, 0, 1],
    "n3_smallest_outer_blind": [0, 0, 0, 0, 1],
    "n4_smallest_outer_blind": [0, 0, 0, 0, 1],
    "n2_classes": 4, "n3_classes": 9, "n4_classes": 16,
    "n2_class_size": 8, "n3_class_size": 27, "n4_class_size": 64,
    "n2_union_find_vs_invariant_disagreements": 0,
    "n3_union_find_vs_invariant_disagreements": 0,
    "n4_union_find_vs_invariant_disagreements": 0,
    "n2_price_counts": [8, 24, 0], "n3_price_counts": [27, 162, 54],
    "n4_price_counts": [64, 576, 384],
    "n2_price_class_counts": [1, 3, 0], "n3_price_class_counts": [1, 6, 2],
    "n4_price_class_counts": [1, 9, 6],
    "n2_price_vs_rule_disagreements": 0, "n3_price_vs_rule_disagreements": 0,
    "n4_price_vs_rule_disagreements": 0,
    "refused_one_arrow_claims_n3": 10,
    "cost": 339461,
}


# ------------------------------------------------------------------ encoding
def all_assignments(n):
    return itertools.product(range(n), repeat=5)


def face_sums(w, n):
    return ((w[0] + w[1] - w[4]) % n, (w[4] + w[2] + w[3]) % n)


def outer_sum(w, n):
    return (w[0] + w[1] + w[2] + w[3]) % n


# ---------------------------------------------- path A: search for a section
def has_section_search(w, n, tally):
    for theta in itertools.product(range(n), repeat=4):
        tally[0] += 1
        if all((theta[h] - theta[t]) % n == w[i] for i, (t, h) in enumerate(ARROWS)):
            return True
    return False


# ---------------------------------------------- path B: two-face flatness test
def has_section_faces(w, n):
    return face_sums(w, n) == (0, 0)


def wrong_outer_criterion(w, n):
    return outer_sum(w, n) == 0


def hamming(u, v):
    return sum(1 for a, b in zip(u, v) if a != b)


def price_rule(w, n):
    f1, f2 = face_sums(w, n)
    if f1 == 0 and f2 == 0:
        return 0
    if f1 == 0 or f2 == 0 or (f1 + f2) % n == 0:
        return 1
    return 2


def verify_repair(w, target, n, claimed_cost, tally):
    """Accept a claimed repair only if the target has a section (search) and differs from
    w on at most claimed_cost arrows."""
    return has_section_search(target, n, tally) and hamming(w, target) <= claimed_cost


# ------------------------------------------------------------------ census
def census_for(n, tally):
    assigns = list(all_assignments(n))
    sections = []
    dis = 0
    for w in assigns:
        s = has_section_search(w, n, tally)
        if s != has_section_faces(w, n):
            dis += 1
        if s:
            sections.append(w)
    sec_set = set(sections)
    outer_zero = [w for w in assigns if wrong_outer_criterion(w, n)]
    wrong = [w for w in outer_zero if w not in sec_set]
    wrong_other = [w for w in sec_set if not wrong_outer_criterion(w, n)]
    smallest = min(wrong) if wrong else None
    # gauge classes by union-find on unit relabellings
    index = {w: i for i, w in enumerate(assigns)}
    parent = list(range(len(assigns)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for w in assigns:
        for v in range(4):
            u = list(w)
            for i, (t, h) in enumerate(ARROWS):
                if h == v:
                    u[i] = (u[i] + 1) % n
                if t == v:
                    u[i] = (u[i] - 1) % n
            a, b = find(index[w]), find(index[tuple(u)])
            if a != b:
                parent[a] = b
    comps = {}
    for w in assigns:
        comps.setdefault(find(index[w]), []).append(w)
    inv = {}
    for w in assigns:
        inv.setdefault(face_sums(w, n), []).append(w)
    uf_part = {frozenset(c) for c in comps.values()}
    inv_part = {frozenset(c) for c in inv.values()}
    uf_dis = len(uf_part ^ inv_part)
    sizes = sorted({len(c) for c in comps.values()})
    # repair price by exhaustive search over all targets that have a section
    price_counts = [0, 0, 0]
    class_price = {}
    price_dis = 0
    for w in assigns:
        best = min(hamming(w, t) for t in sections)
        tally[0] += len(sections)
        if best != price_rule(w, n):
            price_dis += 1
        price_counts[best] += 1
        class_price[face_sums(w, n)] = best
    class_counts = [sum(1 for v in class_price.values() if v == k) for k in range(3)]
    return {
        f"n{n}_total": len(assigns), f"n{n}_sections": len(sections),
        f"n{n}_search_vs_flat_disagreements": dis,
        f"n{n}_outer_zero": len(outer_zero), f"n{n}_outer_blind_wrong": len(wrong) + len(wrong_other),
        f"n{n}_smallest_outer_blind": list(smallest),
        f"n{n}_classes": len(comps), f"n{n}_class_size": sizes[0] if len(sizes) == 1 else -1,
        f"n{n}_union_find_vs_invariant_disagreements": uf_dis,
        f"n{n}_price_counts": price_counts, f"n{n}_price_class_counts": class_counts,
        f"n{n}_price_vs_rule_disagreements": price_dis,
    }


def controls(tally):
    """Valid control and negative cases, all over Z_3."""
    n = 3
    out = {"control_ok": True, "negatives_refused": True}
    # valid: (1,0,0,0,0) has price 1; change arrow e01 to 0, verified independently.
    w = (1, 0, 0, 0, 0)
    out["control_ok"] = (
        verify_repair(w, (0, 0, 0, 0, 0), n, 1, tally)
        and not has_section_search(w, n, tally)
        and price_rule(w, n) == 1
    )
    # negative 1: the outer-blind criterion on the smallest named instance
    blind = (0, 0, 0, 0, 1)
    if not (wrong_outer_criterion(blind, n) and not has_section_search(blind, n, tally)):
        out["negatives_refused"] = False
    # negative 2: price-2 instance, every one-arrow claim must be refused
    p2 = (1, 0, 1, 0, 0)
    refused = 0
    if price_rule(p2, n) != 2:
        out["negatives_refused"] = False
    for i in range(5):
        for val in range(n):
            if val == p2[i]:
                continue
            t = list(p2)
            t[i] = val
            if verify_repair(p2, tuple(t), n, 1, tally):
                out["negatives_refused"] = False
            else:
                refused += 1
    out["refused_one_arrow_claims_n3"] = refused
    # the same instance has an honest cost-2 repair (e01 -> 0, e32 -> 0)
    if not verify_repair(p2, (0, 0, 0, 0, 0), n, 2, tally):
        out["negatives_refused"] = False
    return out


def run_checks(expected=EXPECTED):
    tally = [0]
    counts = {}
    for n in MODULI:
        counts.update(census_for(n, tally))
    ctl = controls(tally)
    counts["refused_one_arrow_claims_n3"] = ctl["refused_one_arrow_claims_n3"]
    counts["cost"] = tally[0]
    mismatches = [
        {"count": k, "expected": expected.get(k), "got": v}
        for k, v in sorted(counts.items()) if expected.get(k) != v
    ]
    ok = not mismatches and ctl["control_ok"] and ctl["negatives_refused"]
    if not ctl["control_ok"]:
        mismatches.append({"count": "control", "expected": True, "got": False})
    if not ctl["negatives_refused"]:
        mismatches.append({"count": "negatives_refused", "expected": True, "got": False})
    res = {"ok": ok, "mismatches": mismatches, "label": LABEL, "bound": BOUND,
           "cost": tally[0], "control_ok": ctl["control_ok"],
           "negatives_refused": ctl["negatives_refused"]}
    res.update(counts)
    return res


def main(argv=None):
    res = run_checks()
    print(json.dumps(res, sort_keys=True))
    print("PASS" if res["ok"] else "FAIL")
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
