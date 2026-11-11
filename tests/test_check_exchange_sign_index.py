"""Tests for scripts/check_exchange_sign_index.py (two-occupant exchange sign index on
1,098 labelled graphs). FINITE_COMPUTATION at the stated bound only.
"""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_exchange_sign_index.py"

spec = importlib.util.spec_from_file_location("check_exchange_sign_index", SCRIPT)
cesi = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cesi)

RESULT = cesi.run_checks()
SQUARE = ((0, 1), (0, 2), (1, 3), (2, 3))
PATH4 = ((0, 1), (1, 2), (2, 3))
STAR4 = ((0, 1), (0, 2), (0, 3))


class ExchangeSignIndexTests(unittest.TestCase):
    def test_control_path_rephasable_square_obstructed(self) -> None:
        self.assertTrue(cesi.controls())
        cfg, le = cesi.config_graph(4, PATH4)
        v = cesi.search(len(cfg), le)
        self.assertEqual(v[0], "gauge")
        self.assertTrue(cesi.verify_gauge(len(cfg), le, v[1]))
        cfg, le = cesi.config_graph(4, SQUARE)
        v = cesi.search(len(cfg), le)
        self.assertEqual(v[0], "odd")
        self.assertTrue(cesi.verify_odd_walk(le, v[1][0], v[1][1]))

    def test_negative_cases_all_refused(self) -> None:
        for name, refused in cesi.negative_cases():
            self.assertTrue(refused, name)

    def test_corrupted_rephasing_refused(self) -> None:
        cfg, le = cesi.config_graph(4, PATH4)
        alpha = list(cesi.search(len(cfg), le)[1])
        alpha[0] = not alpha[0]
        self.assertFalse(cesi.verify_gauge(len(cfg), le, tuple(alpha)))

    def test_odd_walk_with_step_removed_refused(self) -> None:
        cfg, le = cesi.config_graph(4, SQUARE)
        start, steps = cesi.search(len(cfg), le)[1]
        self.assertTrue(cesi.verify_odd_walk(le, start, steps))
        for i in range(len(steps)):
            self.assertFalse(cesi.verify_odd_walk(le, start, steps[:i] + steps[i + 1:]))

    def test_bipartite_alone_disagrees_on_star(self) -> None:
        cfg, le = cesi.config_graph(4, STAR4)
        self.assertTrue(cesi.is_bipartite(4, STAR4))
        self.assertEqual(cesi.search(len(cfg), le)[0], "odd")
        self.assertEqual(RESULT["smallest_bipartite_obstructed"], [4, [[0, 1], [0, 2], [0, 3]]])

    def test_every_count_matches_expected(self) -> None:
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])
        for key, value in cesi.EXPECTED.items():
            self.assertEqual(RESULT[key], value, key)

    def test_headline_numbers(self) -> None:
        self.assertEqual(RESULT["graphs"], 1098)
        self.assertEqual((RESULT["bipartite_rephasable"], RESULT["bipartite_obstructed"],
                          RESULT["nonbipartite_obstructed"]), (249, 177, 672))
        self.assertEqual(RESULT["search_vs_linear_forest_disagreements"], 0)

    def test_end_to_end_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = cesi.main([])
        out = buf.getvalue()
        self.assertEqual(code, 0)
        self.assertIn("PASS", out)
        self.assertIn("FINITE_COMPUTATION", out)

    def test_fundamental_cycles_even_on_path_and_refused_on_square(self) -> None:
        cfg, le = cesi.config_graph(4, PATH4)
        walks = list(cesi.fundamental_walks(len(cfg), le))
        self.assertTrue(walks)
        for root, steps in walks:
            self.assertTrue(cesi.verify_even_walk(le, root, steps))
        cfg, le = cesi.config_graph(4, SQUARE)
        start, steps = cesi.search(len(cfg), le)[1]
        self.assertFalse(cesi.verify_even_walk(le, start, steps))
        self.assertEqual(RESULT["even_cycles_checked"], 330)

    def test_mutation_detected(self) -> None:
        for key in ("bipartite_obstructed", "search_vs_linear_forest_disagreements",
                    "graphs", "even_cycles_checked"):
            mutated = copy.deepcopy(cesi.EXPECTED)
            mutated[key] += 1
            res = cesi.run_checks(expected=mutated)
            self.assertFalse(res["ok"], key)
            self.assertIn(key, [m["name"] for m in res["mismatches"]])


if __name__ == "__main__":
    unittest.main()
