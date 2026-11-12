#!/usr/bin/env python3
"""Finite computation: telling vertices apart by marked neighbourhoods, against symmetries.

What is computed (exact integers and fractions throughout, no floating point).
 1. Every graph on n = 1..6 vertices, one representative per relabelling class. For each:
    connected or not; whether its only symmetry is the identity (search over all vertex
    maps that keep adjacency); whether every two distinct vertices are told apart at some
    number of steps m <= n (search for a marked isomorphism between the induced m-step
    neighbourhoods, as lean4/WitnessedDifference/LeibnizianGraph.lean defines it). Counts
    of each, and the number of graphs where "told apart" and "no symmetry" disagree,
    for connected graphs and for all graphs.
 2. For each connected graph with every pair told apart: the relative indifference K_ij
    (first m with no marked isomorphism), the absolute indifference R_i = max_j K_ij, and
    V' = sum_i 1 / R_i as a fraction. Checked: V' <= n. Reported: the largest V' per n.
 3. Two step-by-step readings of a vertex, compared with "told apart":
    reading A (neighbour counts): the coarsest partition in which two vertices of one
    part have the same number of neighbours in every part;
    reading B (reach sizes): the sequence of sizes of the sets reached by exactly k steps,
    k = 0..2n, from the vertex.
    For n <= 6 connected graphs: how often each reading separates all vertices, and
    whether "separates all" ever holds for a graph with a symmetry (it must not).
 4. Regression (review of 2026-11-12), the path 0 - 1 - 2: the relative indifferences, and
    the absolute indifference read two ways. Reading "total" (IsR of the Lean module): every
    other vertex has a relative indifference, and R_i is the largest. Reading "partial" (the
    definition before the review): R_i is the largest of the relative indifferences that
    exist. Checked: K_01 = K_10 = K_12 = K_21 = 1, K_02 and K_20 do not exist, the total
    reading refuses an absolute indifference to both ends, and the partial reading gives
    each end the value 1.
 5. A 12-vertex graph with 3 neighbours at every vertex, given by its edge list below.
    Checked by search: 18 edges, 3 neighbours each, connected, identity the only symmetry,
    every pair told apart. Reported: the number of parts under readings A and B.

Task, comparison class, cost measure of the one minimum (K_ij). Task: tell vertex i from
vertex j. Comparison class: all maps between the induced m-step neighbourhoods that send
i to j, are one-to-one and onto, and keep adjacency. Cost measure: the least m at which no
such map exists.

Negative cases, each must be refused: "every connected graph on 6 vertices has every pair
told apart"; "an end of the path 0 - 1 - 2 has an absolute indifference"; "some connected graph on 2..5 vertices has every pair told apart" is
reported as found or not found, not assumed; "reading A separates the vertices of the
12-vertex graph"; "V' exceeds n for some graph".

Source: new code for the slice "Leibnizian graph" of the study "Three action principles,
one witness?" (2026-11-11). Nothing is copied from a legacy repository. The definitions
follow a paraphrase of Barbour and Smolin, arXiv:hep-th/9203041 v1, Section 4.

Bound: n <= 6 for the exhaustive part; one graph at n = 12; m <= n.
A pass shows only the counts printed, at these bounds.
"""
import argparse
import itertools
import json
import sys
from fractions import Fraction


def adjacency(n, edges):
    adj = [[False] * n for _ in range(n)]
    for a, b in edges:
        adj[a][b] = adj[b][a] = True
    return adj


def ball(adj, i, m):
    """Vertices within m steps of i."""
    seen = {i}
    for _ in range(m):
        seen |= {v for u in seen for v in range(len(adj)) if adj[u][v]}
    return seen


def marked_iso(adj, src, dst, i, j):
    """Is there a one-to-one onto map src -> dst sending i to j and keeping adjacency?"""
    if len(src) != len(dst):
        return False
    order = [i] + sorted(src - {i})
    image = {}

    def extend(k, used):
        if k == len(order):
            return True
        v = order[k]
        candidates = [j] if k == 0 else sorted(dst - used)
        for w in candidates:
            if all(adj[v][u] == adj[w][image[u]] for u in order[:k]):
                image[v] = w
                if extend(k + 1, used | {w}):
                    return True
                del image[v]
        return False

    return extend(0, set())


def has_symmetry_moving(adj, i, j):
    whole = set(range(len(adj)))
    return marked_iso(adj, whole, whole, i, j)


def asymmetric(adj):
    n = len(adj)
    return not any(has_symmetry_moving(adj, i, j) for i in range(n) for j in range(n) if i != j)


def relative_indifference(adj, i, j):
    """First m <= n with no marked isomorphism of the m-step neighbourhoods, else None."""
    for m in range(len(adj) + 1):
        if not marked_iso(adj, ball(adj, i, m), ball(adj, j, m), i, j):
            return m
    return None


def connected(adj):
    return len(adj) == 0 or len(ball(adj, 0, len(adj))) == len(adj)


def parts_reading_a(adj):
    n = len(adj)
    colour = [0] * n
    while True:
        keys = [(colour[v], tuple(sorted(colour[u] for u in range(n) if adj[v][u]))) for v in range(n)]
        index = {k: c for c, k in enumerate(sorted(set(keys)))}
        new = [index[k] for k in keys]
        if len(set(new)) == len(set(colour)):
            return len(set(new))
        colour = new


def parts_reading_b(adj):
    n = len(adj)
    profiles = []
    for v in range(n):
        current, sizes = {v}, []
        for _ in range(2 * n + 1):
            sizes.append(len(current))
            current = {w for u in current for w in range(n) if adj[u][w]}
        profiles.append(tuple(sizes))
    return len(set(profiles))


def class_representatives(n):
    """One edge list per relabelling class of graphs on n vertices."""
    pairs = list(itertools.combinations(range(n), 2))
    position = {p: k for k, p in enumerate(pairs)}
    perms = list(itertools.permutations(range(n)))
    seen, reps = set(), []
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        edges = [pairs[k] for k in range(len(pairs)) if mask >> k & 1]
        reps.append(edges)
        for p in perms:
            image = 0
            for a, b in edges:
                x, y = p[a], p[b]
                image |= 1 << position[(x, y) if x < y else (y, x)]
            seen.add(image)
    return reps


TWELVE = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
          (10, 11), (11, 0), (0, 7), (1, 11), (2, 10), (3, 5), (4, 9), (6, 8)]


def absolute_indifference(k, n, i, total=True):
    """R_i from the table of relative indifferences k, or None. With total=True every other
    vertex must have a relative indifference with i; with total=False the largest of those
    that exist is taken."""
    values = [k[(i, j)] for j in range(n) if j != i]
    if total and any(v is None for v in values):
        return None
    present = [v for v in values if v is not None]
    return max(present) if present else None


def path3_regression():
    n, adj = 3, adjacency(3, [(0, 1), (1, 2)])
    k = {(i, j): relative_indifference(adj, i, j) for i in range(n) for j in range(n) if i != j}
    row = {"relative_indifferences": {f"{i}{j}": v for (i, j), v in sorted(k.items())},
           "total_reading": [absolute_indifference(k, n, i) for i in range(n)],
           "partial_reading": [absolute_indifference(k, n, i, total=False) for i in range(n)]}
    row["ok"] = (row["relative_indifferences"] == {"01": 1, "02": None, "10": 1, "12": 1,
                                                    "20": None, "21": 1}
                 and row["total_reading"][0] is None and row["total_reading"][2] is None
                 and row["partial_reading"] == [1, 1, 1])
    return row


def run():
    report = {"per_n": {}, "work_units": 0}
    ok = True
    for n in range(1, 7):
        row = {"classes": 0, "connected": 0, "connected_asymmetric": 0,
               "connected_told_apart": 0, "connected_disagreements": 0,
               "all_disagreements": 0, "reading_a_separates_all": 0,
               "reading_b_separates_all": 0, "reading_separates_but_symmetric": 0,
               "told_apart_but_reading_a_does_not_separate": 0,
               "told_apart_but_reading_b_does_not_separate": 0,
               "largest_variety": None, "graphs_at_largest_variety": 0}
        best = None
        for edges in class_representatives(n):
            adj = adjacency(n, edges)
            report["work_units"] += 1
            row["classes"] += 1
            asym = asymmetric(adj)
            k = {(i, j): relative_indifference(adj, i, j)
                 for i in range(n) for j in range(n) if i != j}
            told = all(v is not None for v in k.values())
            if told != asym:
                row["all_disagreements"] += 1
            if not connected(adj):
                continue
            row["connected"] += 1
            row["connected_asymmetric"] += asym
            row["connected_told_apart"] += told
            row["connected_disagreements"] += told != asym
            sep_a = parts_reading_a(adj) == n
            sep_b = parts_reading_b(adj) == n
            row["reading_a_separates_all"] += sep_a
            row["reading_b_separates_all"] += sep_b
            row["reading_separates_but_symmetric"] += (sep_a or sep_b) and not asym
            row["told_apart_but_reading_a_does_not_separate"] += told and not sep_a
            row["told_apart_but_reading_b_does_not_separate"] += told and not sep_b
            if told and n >= 2:
                r = [absolute_indifference(k, n, i) for i in range(n)]
                variety = sum(Fraction(1, x) for x in r)
                if variety > n:
                    ok = False
                if best is None or variety > best:
                    best, row["graphs_at_largest_variety"] = variety, 1
                elif variety == best:
                    row["graphs_at_largest_variety"] += 1
        row["largest_variety"] = None if best is None else str(best)
        if row["connected_disagreements"] or row["reading_separates_but_symmetric"]:
            ok = False
        report["per_n"][str(n)] = row

    adj = adjacency(12, TWELVE)
    k12 = [relative_indifference(adj, i, j) for i in range(12) for j in range(12) if i != j]
    twelve = {"edges": len(TWELVE),
              "neighbours_each": sorted({sum(r) for r in adj}),
              "connected": connected(adj),
              "asymmetric": asymmetric(adj),
              "told_apart": all(v is not None for v in k12),
              "largest_relative_indifference": max(v for v in k12 if v is not None),
              "parts_reading_a": parts_reading_a(adj),
              "parts_reading_b": parts_reading_b(adj)}
    report["twelve_vertex_graph"] = twelve
    if not (twelve["edges"] == 18 and twelve["neighbours_each"] == [3] and twelve["connected"]
            and twelve["asymmetric"] and twelve["told_apart"]):
        ok = False

    report["path3_regression"] = path3 = path3_regression()
    if not path3["ok"]:
        ok = False

    six = report["per_n"]["6"]
    report["negative_cases"] = {
        "every_connected_graph_on_6_told_apart":
            "REFUSED" if six["connected_told_apart"] < six["connected"] else "NOT REFUSED",
        "reading_a_separates_the_12_vertex_graph":
            "REFUSED" if twelve["parts_reading_a"] < 12 else "NOT REFUSED",
        "variety_exceeds_n": "REFUSED" if ok else "NOT REFUSED",
        "absolute_indifference_for_an_end_of_the_path_0_1_2":
            "REFUSED" if path3["total_reading"][0] is None and path3["total_reading"][2] is None
            else "NOT REFUSED",
    }
    if "NOT REFUSED" in report["negative_cases"].values():
        ok = False
    report["some_connected_graph_on_2_to_5_told_apart"] = any(
        report["per_n"][str(n)]["connected_told_apart"] for n in range(2, 6))
    report["verdict"] = "PASS" if ok else "FAIL"
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", help="write the JSON report to this path")
    args = parser.parse_args()
    report = run()
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.report:
        with open(args.report, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text + "\n")
    print(text)
    return 0 if report["verdict"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
