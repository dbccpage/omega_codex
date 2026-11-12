"""Tests for scripts/check_leibnizian_graph.py. FINITE_COMPUTATION at the stated bounds."""
from __future__ import annotations

import importlib.util
import itertools
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_leibnizian_graph.py"
spec = importlib.util.spec_from_file_location("check_leibnizian_graph", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RES = m.run()

# Numbers of graphs and of connected graphs on n vertices up to relabelling, n = 1..6.
CLASSES = [1, 2, 4, 11, 34, 156]
CONNECTED = [1, 1, 2, 6, 21, 112]


def symmetries_by_all_permutations(adj):
    """Independent rule: count the vertex permutations that keep adjacency."""
    n = len(adj)
    return sum(all(adj[p[a]][p[b]] == adj[a][b] for a in range(n) for b in range(n))
               for p in itertools.permutations(range(n)))


def told_apart_by_all_bijections(adj, i, j, m):
    """Independent rule: no bijection of the m-step neighbourhoods sends i to j and keeps
    adjacency. Uses breadth-first distances and every permutation of the target."""
    n = len(adj)

    def reach(s):
        dist = {s: 0}
        frontier = [s]
        while frontier:
            nxt = []
            for u in frontier:
                for v in range(n):
                    if adj[u][v] and v not in dist:
                        dist[v] = dist[u] + 1
                        nxt.append(v)
            frontier = nxt
        return sorted(v for v, d in dist.items() if d <= m)

    src, dst = reach(i), reach(j)
    if len(src) != len(dst):
        return True
    for image in itertools.permutations(dst):
        f = dict(zip(src, image))
        if f[i] == j and all(adj[a][b] == adj[f[a]][f[b]] for a in src for b in src):
            return False
    return True


class T(unittest.TestCase):
    def test_verdict(self):
        self.assertEqual(RES["verdict"], "PASS")

    def test_path3_ends_have_no_absolute_indifference(self):
        """Review of 2026-11-12: the ends of 0 - 1 - 2 are exchanged by a symmetry, so the
        total reading refuses them an absolute indifference; the partial reading did not."""
        row = RES["path3_regression"]
        self.assertTrue(row["ok"], row)
        self.assertEqual(row["total_reading"], [None, 1, None])
        self.assertEqual(row["partial_reading"], [1, 1, 1])
        self.assertEqual(RES["negative_cases"][
            "absolute_indifference_for_an_end_of_the_path_0_1_2"], "REFUSED")
        adj = m.adjacency(3, [(0, 1), (1, 2)])
        for m_steps in range(4):
            self.assertFalse(told_apart_by_all_bijections(adj, 0, 2, m_steps))
        self.assertTrue(told_apart_by_all_bijections(adj, 0, 1, 1))

    def test_class_counts(self):
        for n in range(1, 7):
            row = RES["per_n"][str(n)]
            self.assertEqual(row["classes"], CLASSES[n - 1], n)
            self.assertEqual(row["connected"], CONNECTED[n - 1], n)

    def test_no_disagreement(self):
        for n in range(1, 7):
            row = RES["per_n"][str(n)]
            self.assertEqual(row["connected_disagreements"], 0, n)
            self.assertEqual(row["all_disagreements"], 0, n)
            self.assertEqual(row["reading_separates_but_symmetric"], 0, n)

    def test_asymmetric_against_all_permutations(self):
        for n in range(1, 7):
            count = 0
            for edges in m.class_representatives(n):
                adj = m.adjacency(n, edges)
                alone = symmetries_by_all_permutations(adj) == 1
                self.assertEqual(alone, m.asymmetric(adj), edges)
                count += alone and m.connected(adj)
            self.assertEqual(count, RES["per_n"][str(n)]["connected_asymmetric"], n)

    def test_told_apart_against_all_bijections_on_five_vertices(self):
        for edges in m.class_representatives(5):
            adj = m.adjacency(5, edges)
            for i in range(5):
                for j in range(5):
                    if i == j:
                        continue
                    k = m.relative_indifference(adj, i, j)
                    first = next((s for s in range(6)
                                  if told_apart_by_all_bijections(adj, i, j, s)), None)
                    self.assertEqual(k, first, (edges, i, j))

    def test_twelve_vertex_graph(self):
        t = RES["twelve_vertex_graph"]
        self.assertEqual((t["edges"], t["neighbours_each"]), (18, [3]))
        self.assertTrue(t["connected"] and t["asymmetric"] and t["told_apart"])
        self.assertEqual(t["parts_reading_a"], 1)
        self.assertLess(t["parts_reading_b"], 12)

    def test_variety_bound_is_reached_only_at_six(self):
        self.assertEqual(RES["per_n"]["6"]["largest_variety"], "6")
        for n in range(1, 6):
            self.assertIsNone(RES["per_n"][str(n)]["largest_variety"], n)

    def test_broken_inputs_are_noticed(self):
        """A symmetric graph must not be reported as told apart; a broken edge list of the
        12-vertex graph must not pass its degree check."""
        square = m.adjacency(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
        self.assertFalse(m.asymmetric(square))
        self.assertIsNone(m.relative_indifference(square, 0, 1))
        broken = m.adjacency(12, m.TWELVE[:-1])
        self.assertNotEqual(sorted({sum(r) for r in broken}), [3])


if __name__ == "__main__":
    unittest.main()
