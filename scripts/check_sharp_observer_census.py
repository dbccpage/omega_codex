#!/usr/bin/env python3
"""Finite computation: sharp-observer census on 3 and 4 points, family-knowledge census,
and a window-distinct colouring constructor for k <= 4, d <= 2.

What is computed, on which objects.
- Carrier: the points 0..n-1 with n = 3 or 4. An actor is a table D -> range(n) (all n^n
  of them; every fibre partition occurs). A view is a subset of the carrier, written as a
  bit mask; an observer is a tuple of m views (m = 1 or 2). The observer separates two
  points when some view holds exactly one of them. The observer is SHARP for an actor
  when "observer separates x, y" holds exactly when the actor gives x, y different values.
  It is SUFFICIENT when points it merges are merged by the actor, CONSISTENT when points it
  separates are separated by the actor. It is ABSOLUTE when, for every table on the
  carrier, points it merges get equal values (adequate for every question).
- Part 1 (sharp observers): resolution census (an actor has a sharp m-view observer exactly
  when it has at most 2^m fibres, against exhaustive search over observers; the bit
  observer of the fibre index), absolute-observer census (adequacy over every table
  against "all distinct pairs are separated"), the sufficient/consistent split of sharp
  (over-informative and under-informative counts), and the partition census (actors
  sharply observed by one observer share a partition).
- Part 2 (knowledge): over the eleven families of at most two questions drawn from a
  four-question pool (parity, half, indicator of 1, constant 0) on 4 points and on 3
  points, and over all 27 tables on 3 points as questions: knowledge as determination by
  the joint signature, information as the number of distinct joint signatures, and the
  statements of the Omega module listed below (counts of cases, known cases, violations).
- Part 3 (capacity): for each k <= 4, d <= 2 with k^(2d+1) <= 1100 (twelve pairs), a
  coloured linear arrangement of n = k^(2d+1) + 2d + 1 positions built from a cyclic de
  Bruijn sequence (Lyndon-word concatenation, written here), checked by an independent
  function that slices every radius-d window of the interior positions d < i, i + d < n and
  requires them pairwise distinct. Exhaustive forced collision at n = k^(2d+1) + 2d + 2 for
  the pairs (k, d) with k^n <= 4096.

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
research/two_theorems/model.py (resolution_check, absolute_checks, sufficiency_checks,
sharp_fixes_partition_check, knowledge_checks, tight, forced_collision_exhaustive) and
research/two_theorems/CLAIMS.md (cells TT-05, TT-06, TT-07c, TT-08 to TT-13, TT-15c, TT-42c,
TT-44c). The code here is written anew from what those files check; the legacy model was
run read-only only to obtain reference numbers.

Bound: carriers of 3 and 4 points; observers of 1 view (3 points) and 2 views (3 and 4
points); every table on the carrier; families of at most 2 questions from a pool of 4;
(k, d) with k <= 4, d <= 2; forced collision exhaustive for k^n <= 4096.

Cost measure: the number of (object, object) cases examined, summed over the censuses
(observer-by-actor pairs, family-by-question pairs, colourings, windows). It is a count of
cases looked at, not a bound on work.

A pass shows: at these carriers, view counts, families and (k, d), the recomputed counts equal
the stored counts, the criterion and the exhaustive search never disagree, and each
constructed colouring has pairwise distinct windows at the stated length. The negative cases
(a colouring with one repeated window, a one-view observer on three points) are refused.
A pass does not show: any statement for other carriers, other view counts, other
(k, d), or the general exactness of the capacity size k^(2d+1) + 2d + 2 (legacy cell
TT-07o, not claimed here). The constructions are finite evidence at the tested sizes only.

Omega Lean modules used. WitnessedDifference.FamilyKnowledge (DER-101): Knows is determination
by SigEq, information is the number of distinct joint signatures; the knowledge counts
instantiate knows_member, knows_mono, knows_comp, not_knows_iff_witness,
knows_iff_information_eq, information_append_of_knows, information_lt_of_not_knows,
information_mono, information_le_carrier, aggregates_inert_knows. LocalStrategyCapacity
(DER-100): the capacity counts instantiate colour_window_collision (forced collision at
n >= k^(2d+1) + 2d + 2) and the finite tightness fixture
radius_one_separates_below_threshold; capacity_bound adds a window-local view, which the
census does not have, so it is related and not instantiated. The Lean carrier is
{0, ..., n} with colours below k and deep indices d < i, i + d < n, the same interior as
here: a list length here counts positions and equals the Lean chain length n, whose carrier
has one further point that no deep window reads. Differences: Lean quantifies over
all n and all colourings; here only the stated sizes. The sharp-observer counts (Part 1) have
no merged Lean counterpart found (view-list sharp, absolute and sufficient observers).

AuthorityEffect: None; finite check. Arithmetic is integers only.
"""
from __future__ import annotations

import json
import sys
from itertools import combinations, product

LABEL = "FINITE_COMPUTATION"
BOUND = ("carriers of 3 and 4 points; 1-2 views; all tables; families of <= 2 from a pool of 4; "
         "(k, d) with k <= 4, d <= 2; forced collision for k^n <= 4096")


# ------------------------------------------------------------------ carriers and observers

def tables(n):
    """Every table on the carrier 0..n-1 into range(n)."""
    return list(product(range(n), repeat=n))


def view_masks(n):
    return list(range(1 << n))


def observers(n, m):
    return list(product(view_masks(n), repeat=m))


def obs_signature(E, n):
    """For each point, the tuple of 0/1 membership in the views of E."""
    return [tuple((v >> x) & 1 for v in E) for x in range(n)]


def pairs_of(n):
    return [(x, y) for x in range(n) for y in range(x + 1, n)]


def separation_mask(sigs, n):
    """Bit mask over unordered pairs: observer separates the pair."""
    out = 0
    for t, (x, y) in enumerate(pairs_of(n)):
        if sigs[x] != sigs[y]:
            out |= 1 << t
    return out


def table_mask(p, n):
    out = 0
    for t, (x, y) in enumerate(pairs_of(n)):
        if p[x] != p[y]:
            out |= 1 << t
    return out


def fibre_count(p):
    return len(set(p))


def fibre_index(p):
    """Index of the fibre in order of first occurrence."""
    order = {}
    return tuple(order.setdefault(v, len(order)) for v in p)


def bit_observer(p, m):
    idx = fibre_index(p)
    return tuple(sum(1 << x for x in range(len(p)) if (idx[x] >> b) & 1) for b in range(m))


# ------------------------------------------------------------------ Part 1: sharp observers

def resolution_census(n, m):
    """An actor has a sharp m-view observer iff it has at most 2^m fibres."""
    kernels = {separation_mask(obs_signature(E, n), n) for E in observers(n, m)}
    agree = disagree = attained = 0
    for p in tables(n):
        by_search = table_mask(p, n) in kernels
        by_count = fibre_count(p) <= 2 ** m
        if by_search == by_count:
            agree += 1
        else:
            disagree += 1
        if by_count:
            E = bit_observer(p, m)
            if separation_mask(obs_signature(E, n), n) == table_mask(p, n):
                attained += 1
    return {"presentations": agree + disagree, "agree": agree, "disagree": disagree,
            "bit_observer_sharp": attained}


def is_absolute(n, E):
    """Adequate for every table: points the observer merges get equal values."""
    sigs = obs_signature(E, n)
    for q in tables(n):
        for x in range(n):
            for y in range(n):
                if sigs[x] == sigs[y] and q[x] != q[y]:
                    return False
    return True


def separates_all(n, E):
    sigs = obs_signature(E, n)
    return all(sigs[x] != sigs[y] for x, y in pairs_of(n))


def absolute_census(n, m):
    cases = violations = count = 0
    for E in observers(n, m):
        cases += 1
        a = is_absolute(n, E)
        count += int(a)
        violations += int(a != separates_all(n, E))
    return {"cases": cases, "violations": violations, "absolute": count}


def sufficiency_census(n, m):
    """sharp iff sufficient and consistent, with the two one-sided counts."""
    acts = tables(n)
    cases = violations = over = under = 0
    prs = pairs_of(n)
    for E in observers(n, m):
        sigs = obs_signature(E, n)
        kmask = separation_mask(sigs, n)
        for p in acts:
            cases += 1
            sharp = kmask == table_mask(p, n)
            sufficient = all(p[x] == p[y] for x, y in prs if sigs[x] == sigs[y])
            consistent = all(p[x] != p[y] for x, y in prs if sigs[x] != sigs[y])
            if sharp != (sufficient and consistent):
                violations += 1
            if sufficient and not sharp:
                over += 1
            if consistent and not sufficient:
                under += 1
    return {"cases": cases, "violations": violations, "sufficient_not_sharp": over,
            "consistent_not_sufficient": under}


def partition_census(n, m):
    acts = tables(n)
    canon = [fibre_index(p) for p in acts]
    amask = [table_mask(p, n) for p in acts]
    pairs = viol = 0
    for E in observers(n, m):
        km = separation_mask(obs_signature(E, n), n)
        sharp_ids = [i for i in range(len(acts)) if amask[i] == km]
        for i in sharp_ids:
            for j in sharp_ids:
                pairs += 1
                if canon[i] != canon[j]:
                    viol += 1
    same = differs = 0
    obs_of = [bit_observer(p, m) for p in acts]
    for i in range(len(acts)):
        for j in range(len(acts)):
            if canon[i] == canon[j]:
                same += 1
                if obs_of[i] != obs_of[j]:
                    differs += 1
    # Both pair counts are ORDERED pairs with the diagonal (i = j) included.
    return {"sharp_pairs": pairs, "violations": viol, "same_partition_pairs": same,
            "observer_differs": differs}


# ------------------------------------------------------------------ Part 2: knowledge

def pool_for(n):
    """parity, half, indicator of 1, constant 0, as tuples over the carrier."""
    return [tuple(x % 2 for x in range(n)), tuple(x // 2 for x in range(n)),
            tuple(int(x == 1) for x in range(n)), tuple(0 for _ in range(n))]


def joint_sig(Q, x):
    return tuple(q[x] for q in Q)


def info(n, Q):
    return len({joint_sig(Q, x) for x in range(n)})


def knows(n, Q, q):
    return all(q[x] == q[y] for x in range(n) for y in range(n) if joint_sig(Q, x) == joint_sig(Q, y))


def ignorance_witness(n, Q, q):
    for x in range(n):
        for y in range(n):
            if joint_sig(Q, x) == joint_sig(Q, y) and q[x] != q[y]:
                return (x, y)
    return None


def families(pool, size=2):
    out = []
    for r in range(size + 1):
        out.extend(combinations(range(len(pool)), r))
    return out


def knowledge_census(n, pool, questions):
    """Counts for the FamilyKnowledge statements over the families (index tuples into the
    pool) and the given questions."""
    fams = families(pool)
    c = dict(families=len(fams), cases=0, known=0, unknown=0, stationarity_violations=0,
             witness_violations=0, member_unknown=0, mono_pairs=0, mono_violations=0,
             info_mono_violations=0, info_over_carrier=0, extension_cases=0,
             extension_violations=0, comp_cases=0, comp_violations=0)
    gmaps = list(product(range(n), repeat=n))  # maps g on the values 0..n-1 (values stay below n)
    for f in fams:
        Q = [pool[i] for i in f]
        if info(n, Q) > n:
            c["info_over_carrier"] += 1
        for q in questions:
            c["cases"] += 1
            k = knows(n, Q, q)
            c["known" if k else "unknown"] += 1
            i0, i1 = info(n, Q), info(n, Q + [q])
            if (i1 == i0) != k or (not k and not i1 > i0) or i1 < i0:
                c["stationarity_violations"] += 1
            if (ignorance_witness(n, Q, q) is None) != k:
                c["witness_violations"] += 1
            if k:
                for g in gmaps:
                    c["comp_cases"] += 1
                    if not knows(n, Q, tuple(g[q[x]] for x in range(n))):
                        c["comp_violations"] += 1
                for q2 in questions:
                    c["extension_cases"] += 1
                    if knows(n, Q + [q], q2) != knows(n, Q, q2):
                        c["extension_violations"] += 1
        for member in Q:
            if not knows(n, Q, member):
                c["member_unknown"] += 1
        for f2 in fams:
            if set(f) <= set(f2):
                Q2 = [pool[i] for i in f2]
                if info(n, Q) > info(n, Q2):
                    c["info_mono_violations"] += 1
                for q in questions:
                    if knows(n, Q, q):
                        c["mono_pairs"] += 1
                        if not knows(n, Q2, q):
                            c["mono_violations"] += 1
    return c


# ------------------------------------------------------------------ Part 3: capacity

def lyndon_de_bruijn(k, w):
    """Cyclic sequence of length k^w over 0..k-1 in which every word of length w occurs
    once (concatenation of Lyndon words whose length divides w, in lexicographic order)."""
    a = [-1]
    out = []
    while a:
        a[-1] += 1
        m = len(a)
        if w % m == 0:
            out.extend(a)
        while len(a) < w:
            a.append(a[len(a) - m])
        while a and a[-1] == k - 1:
            a.pop()
    return out


def build_colouring(k, d):
    """Linear arrangement of n = k^(2d+1) + 2d + 1 positions: position 0 is padding (no
    interior window reads it), positions 1.. carry the cycle read around once and then the
    first 2d letters again."""
    w = 2 * d + 1
    cyc = lyndon_de_bruijn(k, w)
    return [0] + [cyc[t % len(cyc)] for t in range(len(cyc) + 2 * d)]


def interior_windows(lst, d):
    """Windows of the interior positions d < i, i + d < len(lst), by direct slicing."""
    return [tuple(lst[i - d:i + d + 1]) for i in range(d + 1, len(lst) - d)]


def repeated_windows(lst, d):
    """Number of interior windows minus number of distinct ones (0 means all distinct)."""
    ws = interior_windows(lst, d)
    return len(ws) - len(set(ws))


def colouring_ok(lst, k, d):
    return all(0 <= c < k for c in lst) and repeated_windows(lst, d) == 0


def capacity_census():
    rows = {}
    for k in range(1, 5):
        for d in range(3):
            w = 2 * d + 1
            if k ** w > 1100:
                continue
            lst = build_colouring(k, d)
            cyc = lyndon_de_bruijn(k, w)
            cyc_windows = {tuple(cyc[(s + t) % len(cyc)] for t in range(w)) for s in range(len(cyc))}
            rows[f"{k},{d}"] = {
                "length": len(lst), "threshold": k ** w + 2 * d + 2,
                "length_is_threshold_minus_1": len(lst) == k ** w + 2 * d + 1,
                "windows": len(interior_windows(lst, d)),
                "ok": colouring_ok(lst, k, d),
                "cycle_windows_distinct": len(cyc) == k ** w == len(cyc_windows),
                "one_past_refused": not colouring_ok(lst + [0], k, d),
            }
    return rows


def forced_collision_census():
    """At n = k^(2d+1) + 2d + 2 positions no colouring has pairwise distinct interior windows."""
    out = {}
    for k, d in ((1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (4, 0), (2, 1)):
        n = k ** (2 * d + 1) + 2 * d + 2
        total = free = 0
        for lst in product(range(k), repeat=n):
            total += 1
            if repeated_windows(list(lst), d) == 0:
                free += 1
        out[f"{k},{d}"] = {"n": n, "colourings": total, "window_distinct": free}
    return out


# ------------------------------------------------------------------ negative cases

def negative_repeated_window():
    """Corrupt the (2, 1) colouring until exactly one window repeats; the checker must refuse
    it. Returns (refused, number_of_repeats)."""
    k, d = 2, 1
    base = build_colouring(k, d)
    assert colouring_ok(base, k, d)
    for pos in range(1, len(base)):
        for c in range(k):
            if c == base[pos]:
                continue
            mutated = base[:pos] + [c] + base[pos + 1:]
            if repeated_windows(mutated, d) == 1:
                return (not colouring_ok(mutated, k, d), repeated_windows(mutated, d))
    return (False, 0)


def negative_absolute():
    """Named instance: the one-view observer holding {0} on the three-point carrier is not
    absolute (it merges 1 and 2). Wrong criterion "some pair is separated" would accept it."""
    n, E = 3, (0b001,)
    refused = not is_absolute(n, E)
    wrong_criterion_accepts = any(obs_signature(E, n)[x] != obs_signature(E, n)[y]
                                  for x, y in pairs_of(n))
    return (refused, wrong_criterion_accepts)


def control_two_points():
    """By hand: on two points the one-view observer holding {0} is absolute; on the carrier
    of two points the constructed (2, 0) colouring is [0, 0, 1] with interior windows (0,), (1,)."""
    return {
        "absolute_two_points": is_absolute(2, (0b01,)),
        "separates_two_points": separates_all(2, (0b01,)),
        "colouring_2_0": build_colouring(2, 0) == [0, 0, 1],
        "windows_2_0": interior_windows([0, 0, 1], 0) == [(0,), (1,)],
        "colouring_2_1_valid": colouring_ok(build_colouring(2, 1), 2, 1),
    }


# ------------------------------------------------------------------ the run

def compute():
    r = {}
    for tag, n, m in (("D3_m1", 3, 1), ("D4_m1", 4, 1), ("D4_m2", 4, 2)):
        for key, v in resolution_census(n, m).items():
            r[f"resolution_{tag}_{key}"] = v
    for tag, n, m in (("D3_m1", 3, 1), ("D4_m2", 4, 2)):
        for key, v in absolute_census(n, m).items():
            r[f"absolute_{tag}_{key}"] = v
    for tag, n, m in (("D3_m1", 3, 1), ("D3_m2", 3, 2), ("D4_m2", 4, 2)):
        for key, v in sufficiency_census(n, m).items():
            r[f"sufficiency_{tag}_{key}"] = v
    for tag, n, m in (("D3_m2", 3, 2), ("D4_m2", 4, 2)):
        for key, v in partition_census(n, m).items():
            r[f"partition_{tag}_{key}"] = v
    for tag, n, qs in (("D4_pool", 4, None), ("D3_pool", 3, None), ("D3_all27", 3, "all")):
        pool = pool_for(n)
        questions = tables(n) if qs == "all" else pool
        for key, v in knowledge_census(n, pool, questions).items():
            r[f"knowledge_{tag}_{key}"] = v
    cap = capacity_census()
    r["capacity_pairs"] = len(cap)
    r["capacity_ok"] = sum(1 for row in cap.values() if row["ok"])
    r["capacity_cycles_ok"] = sum(1 for row in cap.values() if row["cycle_windows_distinct"])
    r["capacity_length_ok"] = sum(1 for row in cap.values() if row["length_is_threshold_minus_1"])
    r["capacity_windows_total"] = sum(row["windows"] for row in cap.values())
    r["capacity_one_past_refused"] = sum(1 for row in cap.values() if row["one_past_refused"])
    forced = forced_collision_census()
    r["forced_pairs"] = len(forced)
    r["forced_colourings_total"] = sum(row["colourings"] for row in forced.values())
    r["forced_window_distinct_total"] = sum(row["window_distinct"] for row in forced.values())
    refused, reps = negative_repeated_window()
    r["neg_repeated_window_refused"] = int(refused)
    r["neg_repeated_window_repeats"] = reps
    abs_refused, wrong_accepts = negative_absolute()
    r["neg_absolute_refused"] = int(abs_refused)
    r["neg_wrong_criterion_disagrees"] = int(wrong_accepts)
    ctl = control_two_points()
    r["control_all_pass"] = int(all(ctl.values()))
    return r, cap, forced


EXPECTED = {
    "absolute_D3_m1_absolute": 0,
    "absolute_D3_m1_cases": 8,
    "absolute_D3_m1_violations": 0,
    "absolute_D4_m2_absolute": 24,
    "absolute_D4_m2_cases": 256,
    "absolute_D4_m2_violations": 0,
    "capacity_cycles_ok": 12,
    "capacity_length_ok": 12,
    "capacity_ok": 12,
    "capacity_one_past_refused": 12,
    "capacity_pairs": 12,
    "capacity_windows_total": 1410,
    "control_all_pass": 1,
    "forced_colourings_total": 8454,
    "forced_pairs": 7,
    "forced_window_distinct_total": 0,
    "knowledge_D3_all27_cases": 297,
    "knowledge_D3_all27_comp_cases": 3321,
    "knowledge_D3_all27_comp_violations": 0,
    "knowledge_D3_all27_extension_cases": 3321,
    "knowledge_D3_all27_extension_violations": 0,
    "knowledge_D3_all27_families": 11,
    "knowledge_D3_all27_info_mono_violations": 0,
    "knowledge_D3_all27_info_over_carrier": 0,
    "knowledge_D3_all27_known": 123,
    "knowledge_D3_all27_member_unknown": 0,
    "knowledge_D3_all27_mono_pairs": 243,
    "knowledge_D3_all27_mono_violations": 0,
    "knowledge_D3_all27_stationarity_violations": 0,
    "knowledge_D3_all27_unknown": 174,
    "knowledge_D3_all27_witness_violations": 0,
    "knowledge_D3_pool_cases": 44,
    "knowledge_D3_pool_comp_cases": 783,
    "knowledge_D3_pool_comp_violations": 0,
    "knowledge_D3_pool_extension_cases": 116,
    "knowledge_D3_pool_extension_violations": 0,
    "knowledge_D3_pool_families": 11,
    "knowledge_D3_pool_info_mono_violations": 0,
    "knowledge_D3_pool_info_over_carrier": 0,
    "knowledge_D3_pool_known": 29,
    "knowledge_D3_pool_member_unknown": 0,
    "knowledge_D3_pool_mono_pairs": 66,
    "knowledge_D3_pool_mono_violations": 0,
    "knowledge_D3_pool_stationarity_violations": 0,
    "knowledge_D3_pool_unknown": 15,
    "knowledge_D3_pool_witness_violations": 0,
    "knowledge_D4_pool_cases": 44,
    "knowledge_D4_pool_comp_cases": 6144,
    "knowledge_D4_pool_comp_violations": 0,
    "knowledge_D4_pool_extension_cases": 96,
    "knowledge_D4_pool_extension_violations": 0,
    "knowledge_D4_pool_families": 11,
    "knowledge_D4_pool_info_mono_violations": 0,
    "knowledge_D4_pool_info_over_carrier": 0,
    "knowledge_D4_pool_known": 24,
    "knowledge_D4_pool_member_unknown": 0,
    "knowledge_D4_pool_mono_pairs": 55,
    "knowledge_D4_pool_mono_violations": 0,
    "knowledge_D4_pool_stationarity_violations": 0,
    "knowledge_D4_pool_unknown": 20,
    "knowledge_D4_pool_witness_violations": 0,
    "neg_absolute_refused": 1,
    "neg_repeated_window_refused": 1,
    "neg_repeated_window_repeats": 1,
    "neg_wrong_criterion_disagrees": 1,
    "partition_D3_m2_observer_differs": 0,
    "partition_D3_m2_same_partition_pairs": 153,
    "partition_D3_m2_sharp_pairs": 2196,
    "partition_D3_m2_violations": 0,
    "partition_D4_m2_observer_differs": 0,
    "partition_D4_m2_same_partition_pairs": 5056,
    "partition_D4_m2_sharp_pairs": 108928,
    "partition_D4_m2_violations": 0,
    "resolution_D3_m1_agree": 27,
    "resolution_D3_m1_bit_observer_sharp": 21,
    "resolution_D3_m1_disagree": 0,
    "resolution_D3_m1_presentations": 27,
    "resolution_D4_m1_agree": 256,
    "resolution_D4_m1_bit_observer_sharp": 88,
    "resolution_D4_m1_disagree": 0,
    "resolution_D4_m1_presentations": 256,
    "resolution_D4_m2_agree": 256,
    "resolution_D4_m2_bit_observer_sharp": 256,
    "resolution_D4_m2_disagree": 0,
    "resolution_D4_m2_presentations": 256,
    "sufficiency_D3_m1_cases": 216,
    "sufficiency_D3_m1_consistent_not_sufficient": 84,
    "sufficiency_D3_m1_sufficient_not_sharp": 18,
    "sufficiency_D3_m1_violations": 0,
    "sufficiency_D3_m2_cases": 1728,
    "sufficiency_D3_m2_consistent_not_sufficient": 312,
    "sufficiency_D3_m2_sufficient_not_sharp": 612,
    "sufficiency_D3_m2_violations": 0,
    "sufficiency_D4_m2_cases": 65536,
    "sufficiency_D4_m2_consistent_not_sufficient": 11664,
    "sufficiency_D4_m2_sufficient_not_sharp": 11664,
    "sufficiency_D4_m2_violations": 0,
}


COST_NAMES_SUFFIX = ("_cases", "_presentations", "_sharp_pairs", "_same_partition_pairs")


def cost_of(counts):
    """Cases examined: observer-by-actor, family-by-question and similar case counters, the
    interior windows checked and the colourings enumerated."""
    total = 0
    for name, v in counts.items():
        if name.endswith(COST_NAMES_SUFFIX) or name in ("capacity_windows_total",
                                                        "forced_colourings_total"):
            total += v
    return total


def run_checks(expected=EXPECTED):
    counts, cap, forced = compute()
    mismatches = []
    for name in sorted(set(expected) | set(counts)):
        if counts.get(name) != expected.get(name):
            mismatches.append({"count": name, "computed": counts.get(name),
                               "expected": expected.get(name)})
    # explicit refusals: the script fails if a negative case is not refused
    refusals = {
        "repeated_window_refused": counts["neg_repeated_window_refused"] == 1,
        "non_absolute_refused": counts["neg_absolute_refused"] == 1,
        "wrong_criterion_disagrees": counts["neg_wrong_criterion_disagrees"] == 1,
        "control_passes": counts["control_all_pass"] == 1,
    }
    for name, ok in refusals.items():
        if not ok:
            mismatches.append({"count": "refusal:" + name, "computed": False, "expected": True})
    return {"ok": not mismatches, "mismatches": mismatches, "label": LABEL, "bound": BOUND,
            "cost": cost_of(counts), "counts": counts, "refusals": refusals,
            "capacity_lengths": {key: row["length"] for key, row in sorted(cap.items())},
            "capacity_thresholds": {key: row["threshold"] for key, row in sorted(cap.items())},
            "forced_collision": forced}


def main(argv=None):
    result = run_checks()
    print(json.dumps(result, sort_keys=True))
    print("PASS" if result["ok"] else "FAIL")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
