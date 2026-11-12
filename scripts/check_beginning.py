#!/usr/bin/env python3
"""Finite computation: support, re-housing, the one-occurrence object, the bill, and steps.

Independent of the Lean module WitnessedDifference.Beginning: places are rebuilt here as
Python ranges, quivers as tuples of sources and targets, relations as sets of pairs. Every
quiver, map, pointed relation and count on the stated finite sets is enumerated, and nothing
is imported from Lean.

What is computed (exhaustive over the stated finite sets).
 1. Support. For every quiver with 1 or 2 occurrences on 1, 2 or 3 places: every related
    pair consists of ends; a place that is no end is in no related pair; the ends are the
    image of the gluing; the classes of ends under "glued to the same place", built by
    merging ends pairwise, map to places one class to one place and different classes to
    different places; that map reaches every place exactly when every place is an end.
    Count: supported quivers, 54 of 112.
 2. Re-housing. For every quiver of item 1 and every map j of its places into 1, 2 or 3
    places. When j is injective: (j x, j y) is related after exactly when (x, y) was; the
    relation has a loop after exactly when it had one; no place outside the image of j is an
    end; every place is an end after exactly when every place was and j reaches every
    place. For every j: an occurrence whose two ends j sends to one place gives a loop
    there. Counts: 3532 pairs of a quiver and a map, 712 of them with an injective map; 816
    pairs in which a relation without a loop gets one (all with a map that is not injective).
    The fixture: the two unglued ends of one occurrence sent to one place.
 3. The one-occurrence object. For every pointed relation on 1, 2 or 3 points (a relation
    and an ordered pair it contains; 2337 of them): the number of maps from the
    one-occurrence object that carry the pointing and preserve the relation is 1. For the
    object with two occurrences, pointed at the first: 2 such maps into the two-point
    relation with both edges, 1 into the two-point relation with one edge, and the number of
    targets among the 2337 with a count other than 1 is 2323: all but the 14 relations with
    one edge only. The maps between the
    one-occurrence object and the two-point relation with one edge compose to the identity
    both ways. With unglued ends and 1, 2 or 3 occurrences: the gluing is the identity,
    every place is an end, and no pair is related both ways.
 4. The bill. Among the 2337 pointed relations, those without a loop (196): the two
    designated points differ in every one; 192 have a third place and 4 have none; 188 have
    a second edge and 8 have none; the map from the one-occurrence object is injective into
    every one. Among those with a loop, the map is injective exactly when the designated
    points differ.
 5. Steps. For every relation on 1, 2 or 3 states and every count with values 0, 1, 2 on
    them: when every related pair strictly raises the count, the relation has no loop and no
    pair related both ways, and for each of its edges the map from the one-occurrence object
    onto the two states of the edge is injective. Counts: 102 such pairs of a relation and a
    count with at least one edge. With "does not lower" for "strictly raises": 4287 pairs
    with at least one edge, 3771 of them with a loop. "Add one" on 0..5 strictly raises the
    identity count.

Every expected count is also counted by hand in the comments of run_checks.

Scope: finite enumeration on the stated sizes. It supports the Lean statements on these
instances and establishes nothing about other carriers. Label FINITE_COMPUTATION.
"""
from __future__ import annotations

import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
PLACE_SIZES = (1, 2, 3)
OCCURRENCE_COUNTS = (1, 2)
COUNT_VALUES = (0, 1, 2)


def all_relations(n):
    pairs = [(x, y) for x in range(n) for y in range(n)]
    for bits in itertools.product((False, True), repeat=len(pairs)):
        yield frozenset(p for p, keep in zip(pairs, bits) if keep)


def all_maps(domain, codomain):
    for values in itertools.product(range(codomain), repeat=domain):
        yield values


def all_quivers():
    for count in OCCURRENCE_COUNTS:
        for n in PLACE_SIZES:
            for s in all_maps(count, n):
                for t in all_maps(count, n):
                    yield count, n, s, t


def has_loop(rel):
    return any(x == y for x, y in rel)


def related_both_ways(rel):
    return any((y, x) in rel for x, y in rel)


def q_rel(s, t):
    """Relation of a quiver given as source and target tuples indexed by occurrence."""
    return frozenset((s[o], t[o]) for o in range(len(s)))


def end_s(o):
    return (o, False)


def end_t(o):
    return (o, True)


def all_ends(count):
    return [(o, bit) for o in range(count) for bit in (False, True)]


def glue(s, t, end):
    o, bit = end
    return t[o] if bit else s[o]


def is_end(s, t, v):
    return any(s[o] == v or t[o] == v for o in range(len(s)))


def supported(s, t, n):
    return all(is_end(s, t, v) for v in range(n))


def is_injective(j):
    return len(set(j)) == len(j)


def glue_classes(s, t):
    """Classes of ends under "glued to the same place", built by merging ends pairwise."""
    ends = all_ends(len(s))
    parent = {e: e for e in ends}

    def find(e):
        while parent[e] != e:
            e = parent[e]
        return e

    for p in ends:
        for q in ends:
            if glue(s, t, p) == glue(s, t, q):
                parent[find(p)] = find(q)
    classes = {}
    for e in ends:
        classes.setdefault(find(e), []).append(e)
    return list(classes.values())


def homs(src_points, src_rel, src_a, src_b, dst_n, dst_rel, dst_a, dst_b):
    """Maps of the source points into range(dst_n) that carry the pointing and the relation."""
    found = []
    for values in itertools.product(range(dst_n), repeat=len(src_points)):
        f = dict(zip(src_points, values))
        if f[src_a] == dst_a and f[src_b] == dst_b and preserves(f, src_rel, dst_rel):
            found.append(f)
    return found


def preserves(f, rel_from, rel_to):
    return all((f[x], f[y]) in rel_to for x, y in rel_from)


def own_ends_object(count):
    """Points, relation and pointing of the object with unglued ends, pointed at occurrence 0."""
    return (all_ends(count), frozenset((end_s(o), end_t(o)) for o in range(count)),
            end_s(0), end_t(0))


def pointed_relations():
    for n in PLACE_SIZES:
        for rel in all_relations(n):
            for a, b in sorted(rel):
                yield n, rel, a, b


def strictly_raises(rel, mu):
    return all(mu[x] < mu[y] for x, y in rel)


def does_not_lower(rel, mu):
    return all(mu[x] <= mu[y] for x, y in rel)


def check_support():
    quivers = supported_count = 0
    ok_related = ok_unoccupied = ok_image = ok_classes = ok_onto = True
    for count, n, s, t in all_quivers():
        quivers += 1
        rel = q_rel(s, t)
        if not all(is_end(s, t, x) and is_end(s, t, y) for x, y in rel):
            ok_related = False
        for v in range(n):
            if not is_end(s, t, v) and any(v in pair for pair in rel):
                ok_unoccupied = False
        image = {glue(s, t, e) for e in all_ends(count)}
        if image != {v for v in range(n) if is_end(s, t, v)}:
            ok_image = False
        classes = glue_classes(s, t)
        landing = [{glue(s, t, e) for e in cls} for cls in classes]
        if not all(len(places) == 1 for places in landing):
            ok_classes = False
        reached = [next(iter(places)) for places in landing]
        if len(set(reached)) != len(reached):
            ok_classes = False
        if (set(reached) == set(range(n))) != supported(s, t, n):
            ok_onto = False
        if supported(s, t, n):
            supported_count += 1
    return quivers, supported_count, ok_related, ok_unoccupied, ok_image, ok_classes, ok_onto


def check_rehousing():
    pairs = injective_pairs = loops_made = loops_made_by_injective = 0
    ok_rel = ok_irrefl = ok_outside = ok_support = ok_merge = True
    for count, n, s, t in all_quivers():
        rel = q_rel(s, t)
        for m in PLACE_SIZES:
            for j in all_maps(n, m):
                pairs += 1
                js = tuple(j[v] for v in s)
                jt = tuple(j[v] for v in t)
                after = q_rel(js, jt)
                for o in range(count):
                    if j[s[o]] == j[t[o]] and (j[s[o]], j[s[o]]) not in after:
                        ok_merge = False
                if not has_loop(rel) and has_loop(after):
                    loops_made += 1
                    if is_injective(j):
                        loops_made_by_injective += 1
                if not is_injective(j):
                    continue
                injective_pairs += 1
                if any(((j[x], j[y]) in after) != ((x, y) in rel)
                       for x in range(n) for y in range(n)):
                    ok_rel = False
                if has_loop(after) != has_loop(rel):
                    ok_irrefl = False
                if any(is_end(js, jt, v) for v in range(m) if v not in j):
                    ok_outside = False
                onto = set(j) == set(range(m))
                if supported(js, jt, m) != (supported(s, t, n) and onto):
                    ok_support = False
    points, rel, _, _ = own_ends_object(1)
    collapsed = frozenset((0, 0) for _ in rel)
    fixture = not has_loop(rel) and has_loop(collapsed) and len(points) == 2
    return (pairs, injective_pairs, loops_made, loops_made_by_injective, ok_rel, ok_irrefl,
            ok_outside, ok_support, ok_merge, fixture)


def check_object():
    one = own_ends_object(1)
    two = own_ends_object(2)
    targets = one_counts_other_than_one = two_counts_other_than_one = 0
    for n, rel, a, b in pointed_relations():
        targets += 1
        if len(homs(*one, n, rel, a, b)) != 1:
            one_counts_other_than_one += 1
        if len(homs(*two, n, rel, a, b)) != 1:
            two_counts_other_than_one += 1
    both_edges = frozenset({(0, 1), (1, 0)})
    one_edge = frozenset({(0, 1)})
    two_into_both = len(homs(*two, 2, both_edges, 0, 1))
    two_into_one_edge = len(homs(*two, 2, one_edge, 0, 1))
    out = homs(*one, 2, one_edge, 0, 1)
    points, rel, a, b = one
    back = [f for f in itertools.product(points, repeat=2)
            if f[0] == a and f[1] == b and all((f[x], f[y]) in rel for x, y in one_edge)]
    iso = (len(out) == 1 and len(back) == 1
           and all(back[0][out[0][p]] == p for p in points)
           and all(out[0][back[0][v]] == v for v in range(2)))
    # the test for "related both ways" sees the reverse edge and nothing else
    ok_own = related_both_ways(both_edges) and not related_both_ways(one_edge)
    for count in (1, 2, 3):
        s = tuple(end_s(o) for o in range(count))
        t = tuple(end_t(o) for o in range(count))
        ends = all_ends(count)
        rel_own = frozenset((s[o], t[o]) for o in range(count))
        if not all(glue(s, t, e) == e for e in ends):
            ok_own = False
        if not all(any(s[o] == e or t[o] == e for o in range(count)) for e in ends):
            ok_own = False
        if related_both_ways(rel_own) or has_loop(rel_own):
            ok_own = False
    return (targets, one_counts_other_than_one, two_counts_other_than_one, two_into_both,
            two_into_one_edge, iso, ok_own)


def check_bill():
    one = own_ends_object(1)
    models = with_third = with_second_edge = 0
    ok_ne = ok_embeds = ok_loop_case = True
    for n, rel, a, b in pointed_relations():
        maps = homs(*one, n, rel, a, b)
        injective = all(len(set(f.values())) == len(f) for f in maps)
        if has_loop(rel):
            if injective != (a != b):
                ok_loop_case = False
            continue
        models += 1
        if a == b:
            ok_ne = False
        if not injective:
            ok_embeds = False
        if any(x != a and x != b for x in range(n)):
            with_third += 1
        if any(pair != (a, b) for pair in rel):
            with_second_edge += 1
    return models, with_third, with_second_edge, ok_ne, ok_embeds, ok_loop_case


def check_steps():
    one = own_ends_object(1)
    strict = weak = weak_with_loop = 0
    ok_oneway = ok_carries = True
    for n in PLACE_SIZES:
        for rel in all_relations(n):
            if not rel:
                continue
            for mu in itertools.product(COUNT_VALUES, repeat=n):
                if does_not_lower(rel, mu):
                    weak += 1
                    if has_loop(rel):
                        weak_with_loop += 1
                if not strictly_raises(rel, mu):
                    continue
                strict += 1
                if has_loop(rel) or related_both_ways(rel):
                    ok_oneway = False
                for a, b in rel:
                    maps = homs(*one, n, rel, a, b)
                    if len(maps) != 1 or len(set(maps[0].values())) != 2:
                        ok_carries = False
    succ = frozenset((x, x + 1) for x in range(5))
    ok_succ = strictly_raises(succ, tuple(range(6)))
    return strict, weak, weak_with_loop, ok_oneway, ok_carries, ok_succ


def run_checks():
    quivers, supported_count, s_related, s_unoccupied, s_image, s_classes, s_onto = \
        check_support()
    (pairs, injective_pairs, loops_made, loops_by_injective, r_rel, r_irrefl, r_outside,
     r_support, r_merge, r_fixture) = check_rehousing()
    (targets, one_other, two_other, two_into_both, two_into_one_edge, o_iso, o_own) = \
        check_object()
    models, with_third, with_second_edge, b_ne, b_embeds, b_loop_case = check_bill()
    strict, weak, weak_with_loop, e_oneway, e_carries, e_succ = check_steps()
    counts = {
        "quivers": quivers,
        "supported_quivers": supported_count,
        "quiver_map_pairs": pairs,
        "quiver_map_pairs_with_injective_map": injective_pairs,
        "pairs_where_a_loop_is_made": loops_made,
        "pairs_where_an_injective_map_makes_a_loop": loops_by_injective,
        "pointed_relations": targets,
        "targets_where_one_occurrence_has_not_exactly_one_map": one_other,
        "targets_where_two_occurrences_have_not_exactly_one_map": two_other,
        "maps_from_two_occurrences_into_both_edges": two_into_both,
        "maps_from_two_occurrences_into_one_edge": two_into_one_edge,
        "models_of_the_bill": models,
        "models_with_a_third_place": with_third,
        "models_with_a_second_edge": with_second_edge,
        "strictly_raising_pairs": strict,
        "not_lowering_pairs": weak,
        "not_lowering_pairs_with_a_loop": weak_with_loop,
    }
    expected = {
        # n^2 quivers with one occurrence and n^4 with two: (1 + 4 + 9) + (1 + 16 + 81).
        "quivers": 112,
        # one occurrence: 1 on one place, 2 on two, 0 on three. Two occurrences: 1 on one
        # place, 16 - 2 on two, and the 36 maps of four ends onto three places.
        "supported_quivers": 3 + 1 + 14 + 36,
        # a quiver on n places times the maps into 1, 2, 3 places: 2 * (1 + 2 + 3) for n = 1,
        # 20 * (1 + 4 + 9) for n = 2, 90 * (1 + 8 + 27) for n = 3.
        "quiver_map_pairs": 3532,
        # injective maps: n = 1 into 1, 2, 3 places: 6; n = 2: 0 + 2 + 6; n = 3: 6.
        "quiver_map_pairs_with_injective_map": 2 * 6 + 20 * 8 + 90 * 6,
        # one occurrence without a loop: 2 quivers on two places with 1 + 2 + 3 merging maps,
        # 6 on three places with 1 + 4 + 9. Two occurrences: 4 quivers on two places with 6
        # merging maps; on three places 12 quivers on one pair of places with 14 maps and 24
        # on two pairs with 14 + 14 - 6.
        "pairs_where_a_loop_is_made": 2 * 6 + 6 * 14 + 4 * 6 + 12 * 14 + 24 * 22,
        "pairs_where_an_injective_map_makes_a_loop": 0,
        # relations containing the pointed pair: 1 on one point, 4 * 2^3 on two, 9 * 2^8 on three.
        "pointed_relations": 1 + 32 + 2304,
        "targets_where_one_occurrence_has_not_exactly_one_map": 0,
        # the second occurrence may go along any edge of the target, so the count is the
        # number of edges; it is 1 for the n^2 one-edge relations on n points only.
        "targets_where_two_occurrences_have_not_exactly_one_map": 2337 - (1 + 4 + 9),
        "maps_from_two_occurrences_into_both_edges": 2,
        "maps_from_two_occurrences_into_one_edge": 1,
        # no loop: 2 * 2 on two points, 6 * 2^5 on three.
        "models_of_the_bill": 4 + 192,
        "models_with_a_third_place": 192,
        # a second edge: 2 on two points, 6 * (2^5 - 1) on three.
        "models_with_a_second_edge": 2 + 186,
        # two states: 6 counts with distinct values, one relation each. Three states: 6
        # counts with three values (7 relations each), 18 with two values (3 each).
        "strictly_raising_pairs": 6 + 6 * 7 + 18 * 3,
        # one state: 3. Two states: 3 * 15 + 6 * 7. Three states: 3 * 511 + 6 * 63 + 18 * 127.
        "not_lowering_pairs": 3 + 87 + 4197,
        # the same, less the relations without a loop: 3; 3 * 12 + 6 * 6;
        # 3 * 448 + 6 * 56 + 18 * 112.
        "not_lowering_pairs_with_a_loop": 3 + 72 + 3696,
    }
    checks = {
        "related_places_are_ends": s_related,
        "unoccupied_place_is_unrelated": s_unoccupied,
        "ends_are_the_image_of_the_gluing": s_image,
        "glue_classes_map_injectively_to_places": s_classes,
        "classes_reach_every_place_iff_supported": s_onto,
        "injective_map_keeps_the_relation": r_rel,
        "injective_map_keeps_loops_and_their_absence": r_irrefl,
        "places_outside_the_image_are_no_ends": r_outside,
        "support_after_iff_support_and_onto": r_support,
        "merged_ends_make_a_loop": r_merge,
        "collapse_of_one_occurrence_makes_a_loop": r_fixture,
        "one_occurrence_and_one_edge_are_isomorphic": o_iso,
        "unglued_ends_supported_and_one_way": o_own,
        "models_have_distinct_designated_points": b_ne,
        "one_occurrence_embeds_in_every_model": b_embeds,
        "with_a_loop_injective_iff_points_differ": b_loop_case,
        "strict_rise_gives_no_loop_and_one_way": e_oneway,
        "every_strict_step_carries_the_one_occurrence_object": e_carries,
        "add_one_strictly_raises_the_identity_count": e_succ,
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
