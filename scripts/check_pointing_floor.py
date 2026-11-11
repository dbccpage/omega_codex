#!/usr/bin/env python3
"""Finite computation: the least relation on a pair, two independence pairs, quivers with
unshared ends, and half-occurrences with a partner map.

Independent of the Lean module WitnessedDifference.PointingFloor: carriers are rebuilt here as
Python ranges and relations as sets of pairs, every relation or map on the stated finite sets
is enumerated, and nothing is imported from Lean.

What is computed (exhaustive over the stated finite sets).
 1. Least relation. For every carrier of size 1, 2, 3 and every ordered pair (a, b): the
    relation {(a, b)} is contained in every relation that contains (a, b); it has no loop
    exactly when a != b; it lacks the pair (b, a) exactly when a != b.
 2. No-loops is not recovered. On two points with pointing (0, 1): the relations that
    contain (0, 1), do not contain (1, 0), with 0 != 1. Expected 4 (the pair, plus any subset
    of the two loops), of which exactly 1 has no loop. The relation "everything points at 1"
    is among the 4, has a loop, and differs from the one-pair relation at (1, 1) only.
 3. The pointing is not recovered. The path 0 -> 1 -> 2 on three points, pointed at (0, 1)
    and at (1, 2). All 27 maps of the carrier: the number that preserve the relation and
    carry one pointing to the other, in each direction. Expected 0 and 0. Control: the number
    that preserve the relation and the pointing (0, 1) itself, expected 1 (the identity).
 4. Quivers. For every quiver with 1 or 2 occurrences on 1, 2 or 3 vertices (all source and
    target maps): the relation "some occurrence runs from x to y" has no loop exactly when
    no occurrence has equal source and target; it equals the image of the unshared-ends
    relation under the gluing of ends; the half relation of the deck swap equals its
    symmetric closure. For the unshared-ends quiver itself and every token: the pair
    (source end, target end) is related, the relation has no loop, the reverse pair is not
    related, and related ends carry different end bits.
 5. Half-occurrences. For every map i of a set of 1, 2 or 3 halves into itself, with the
    halves as vertices: the relation "x and i x" has no loop exactly when i has no fixed
    point; when i is an involution the relation is symmetric. Counts on three halves:
    involutions without fixed point, expected 0; maps without fixed point whose relation
    has a one-way pair, expected 8 (every fixed-point-free map of three points). The identity
    is an involution whose relation is reflexive.
 6. The half relation does not determine the direction. For every quiver of item 4 the
    reversed quiver (source and target exchanged) has the converse relation and the same
    half relation. The one-occurrence quiver from 0 to 1 on two vertices and its reverse
    have different relations and equal half relations. Count: enumerated quivers whose
    relation differs from that of the reverse, expected 84 of 112 (8 with one occurrence, 76 with two).

Scope: finite enumeration on carriers of size at most 3. It supports the Lean statements on
these instances and proves nothing about other carriers. Label FINITE_COMPUTATION.
"""
from __future__ import annotations

import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
CARRIER_SIZES = (1, 2, 3)
OCCURRENCE_COUNTS = (1, 2)


def all_relations(n):
    pairs = [(x, y) for x in range(n) for y in range(n)]
    for bits in itertools.product((False, True), repeat=len(pairs)):
        yield frozenset(p for p, keep in zip(pairs, bits) if keep)


def all_maps(domain, codomain):
    for values in itertools.product(range(codomain), repeat=domain):
        yield values


def has_loop(rel):
    return any(x == y for x, y in rel)


def edge(a, b):
    return frozenset({(a, b)})


def is_symmetric(rel):
    return all((y, x) in rel for x, y in rel)


def q_rel(s, t):
    """Relation of a quiver given as source and target tuples indexed by occurrence."""
    return frozenset((s[o], t[o]) for o in range(len(s)))


def end_s(o):
    return (o, False)


def end_t(o):
    return (o, True)


def glue(s, t, end):
    o, bit = end
    return t[o] if bit else s[o]


def deck(end):
    o, bit = end
    return (o, not bit)


def own_ends_rel(count):
    return frozenset((end_s(o), end_t(o)) for o in range(count))


def half_rel(partner, vertex_of, halves):
    return frozenset((vertex_of(h), vertex_of(partner(h))) for h in halves)


def preserves(f, rel_from, rel_to):
    return all((f[x], f[y]) in rel_to for x, y in rel_from)


def check_least_relation():
    ok_least = ok_irrefl = ok_oneway = True
    cases = 0
    for n in CARRIER_SIZES:
        for a in range(n):
            for b in range(n):
                cases += 1
                e = edge(a, b)
                for rel in all_relations(n):
                    if (a, b) in rel and not e <= rel:
                        ok_least = False
                if (not has_loop(e)) != (a != b):
                    ok_irrefl = False
                if ((b, a) not in e) != (a != b):
                    ok_oneway = False
    return cases, ok_least, ok_irrefl, ok_oneway


def check_no_loops_not_recovered():
    a, b = 0, 1
    candidates = [rel for rel in all_relations(2)
                  if (a, b) in rel and (b, a) not in rel and a != b]
    without_loop = [rel for rel in candidates if not has_loop(rel)]
    loop_rel = frozenset((x, 1) for x in range(2))
    off_diagonal_agree = all(((x, y) in loop_rel) == ((x, y) in edge(a, b))
                             for x in range(2) for y in range(2) if x != y)
    return (len(candidates), len(without_loop), loop_rel in candidates and has_loop(loop_rel),
            off_diagonal_agree, without_loop == [edge(a, b)])


def check_pointing_not_recovered():
    path = frozenset({(0, 1), (1, 2)})
    first, second = (0, 1), (1, 2)

    def homs(src, dst):
        return [f for f in all_maps(3, 3)
                if f[src[0]] == dst[0] and f[src[1]] == dst[1] and preserves(f, path, path)]

    return (len(homs(first, second)), len(homs(second, first)), homs(first, first),
            not has_loop(path))


def check_quivers():
    quivers = 0
    ok_irrefl = ok_glued = ok_half = True
    for count in OCCURRENCE_COUNTS:
        ends = [(o, bit) for o in range(count) for bit in (False, True)]
        for n in CARRIER_SIZES:
            for s in all_maps(count, n):
                for t in all_maps(count, n):
                    quivers += 1
                    rel = q_rel(s, t)
                    if (not has_loop(rel)) != all(s[o] != t[o] for o in range(count)):
                        ok_irrefl = False
                    glued = frozenset((glue(s, t, u), glue(s, t, v))
                                      for u, v in own_ends_rel(count))
                    if glued != rel:
                        ok_glued = False
                    half = half_rel(deck, lambda e: glue(s, t, e), ends)
                    closure = rel | frozenset((y, x) for x, y in rel)
                    if half != closure:
                        ok_half = False
    ok_own = True
    tokens = 0
    for count in OCCURRENCE_COUNTS:
        rel = own_ends_rel(count)
        for o in range(count):
            tokens += 1
            if not ((end_s(o), end_t(o)) in rel and not has_loop(rel)
                    and (end_t(o), end_s(o)) not in rel):
                ok_own = False
        if not all(x[1] != y[1] for x, y in rel):
            ok_own = False
    return quivers, tokens, ok_irrefl, ok_glued, ok_half, ok_own


def deck_half_rel(s, t):
    ends = [(o, bit) for o in range(len(s)) for bit in (False, True)]
    return half_rel(deck, lambda e: glue(s, t, e), ends)


def check_direction_not_recovered():
    ok_converse = ok_same_half = True
    differing = 0
    for count in OCCURRENCE_COUNTS:
        for n in CARRIER_SIZES:
            for s in all_maps(count, n):
                for t in all_maps(count, n):
                    rel, rev = q_rel(s, t), q_rel(t, s)
                    if rev != frozenset((y, x) for x, y in rel):
                        ok_converse = False
                    if deck_half_rel(s, t) != deck_half_rel(t, s):
                        ok_same_half = False
                    if rel != rev:
                        differing += 1
    fwd_s, fwd_t = (0,), (1,)
    fixture = (q_rel(fwd_s, fwd_t) != q_rel(fwd_t, fwd_s)
               and (0, 1) in q_rel(fwd_s, fwd_t) and (0, 1) not in q_rel(fwd_t, fwd_s)
               and deck_half_rel(fwd_s, fwd_t) == deck_half_rel(fwd_t, fwd_s))
    return differing, ok_converse, ok_same_half, fixture


def check_halves():
    ok_irrefl = ok_symm = ok_identity = True
    maps = 0
    free_involutions_on_three = 0
    free_maps_on_three = 0
    free_maps_on_three_one_way = 0
    for n in CARRIER_SIZES:
        halves = range(n)
        for i in all_maps(n, n):
            maps += 1
            rel = half_rel(lambda h: i[h], lambda h: h, halves)
            free = all(i[h] != h for h in halves)
            involution = all(i[i[h]] == h for h in halves)
            if (not has_loop(rel)) != free:
                ok_irrefl = False
            if involution and not is_symmetric(rel):
                ok_symm = False
            if n == 3 and free:
                free_maps_on_three += 1
                if involution:
                    free_involutions_on_three += 1
                if not is_symmetric(rel):
                    free_maps_on_three_one_way += 1
        identity = tuple(halves)
        id_rel = half_rel(lambda h: identity[h], lambda h: h, halves)
        if id_rel != frozenset((h, h) for h in halves):
            ok_identity = False
    return (maps, free_involutions_on_three, free_maps_on_three, free_maps_on_three_one_way,
            ok_irrefl, ok_symm, ok_identity)


def run_checks():
    pairs, least, edge_irrefl, edge_oneway = check_least_relation()
    k5_candidates, k5_without_loop, k5_loop_in, k5_off_diag, k5_only_edge = \
        check_no_loops_not_recovered()
    homs_12, homs_21, homs_self, path_irrefl = check_pointing_not_recovered()
    quivers, tokens, q_irrefl, q_glued, q_half, q_own = check_quivers()
    maps, free_inv3, free3, free3_one_way, h_irrefl, h_symm, h_identity = check_halves()
    differing, d_converse, d_same_half, d_fixture = check_direction_not_recovered()
    counts = {
        "quivers_differing_from_reverse": differing,
        "pointed_pairs": pairs,
        "one_way_pointed_relations_on_two": k5_candidates,
        "of_which_without_loop": k5_without_loop,
        "morphisms_first_to_second_pointing": homs_12,
        "morphisms_second_to_first_pointing": homs_21,
        "morphisms_first_pointing_to_itself": len(homs_self),
        "quivers": quivers,
        "tokens": tokens,
        "partner_maps": maps,
        "free_involutions_on_three": free_inv3,
        "free_maps_on_three": free3,
        "free_maps_on_three_with_one_way_pair": free3_one_way,
    }
    expected = {
        "quivers_differing_from_reverse": 84,
        "pointed_pairs": 14,
        "one_way_pointed_relations_on_two": 4,
        "of_which_without_loop": 1,
        "morphisms_first_to_second_pointing": 0,
        "morphisms_second_to_first_pointing": 0,
        "morphisms_first_pointing_to_itself": 1,
        "quivers": 112,
        "tokens": 3,
        "partner_maps": 32,
        "free_involutions_on_three": 0,
        "free_maps_on_three": 8,
        "free_maps_on_three_with_one_way_pair": 8,
    }
    checks = {
        "reverse_quiver_has_converse_relation": d_converse,
        "reverse_quiver_has_same_half_relation": d_same_half,
        "forward_and_reverse_fixture_differ_with_equal_halves": d_fixture,
        "edge_is_least": least,
        "edge_irreflexive_iff_distinct": edge_irrefl,
        "edge_one_way_iff_distinct": edge_oneway,
        "loop_relation_is_one_way_with_loop": k5_loop_in,
        "loop_relation_differs_on_diagonal_only": k5_off_diag,
        "only_loop_free_candidate_is_the_edge": k5_only_edge,
        "self_morphism_is_identity": homs_self == [(0, 1, 2)],
        "path_irreflexive": path_irrefl,
        "quiver_irreflexive_iff_no_loop_occurrence": q_irrefl,
        "quiver_is_glued_image": q_glued,
        "deck_half_relation_is_symmetric_closure": q_half,
        "own_ends_reading_a_and_one_way": q_own,
        "half_irreflexive_iff_fixed_point_free": h_irrefl,
        "involution_gives_symmetric": h_symm,
        "identity_relation_is_reflexive": h_identity,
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
