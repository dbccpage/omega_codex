"""Tests for scripts/check_natural_section_holonomy_census.py (natural sections, holonomy
criterion against an independent search, hop fixtures). FINITE_COMPUTATION on declared bounds.
"""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_natural_section_holonomy_census.py"

spec = importlib.util.spec_from_file_location("check_natural_section_holonomy_census", SCRIPT)
nsh = importlib.util.module_from_spec(spec)
spec.loader.exec_module(nsh)

SWAP, IDENT = (1, 0), (0, 1)


class ControlTests(unittest.TestCase):
    def test_control_path_with_swap_has_section_through_both_points(self) -> None:
        nobj, edges = nsh.GRAPHS["P3"]
        arrows = nsh.assignment_arrows(edges, [SWAP, IDENT])
        self.assertEqual(nsh.section_points_by_search(nobj, arrows, 2), [{0, 1}])
        sec = (0, 1, 1)
        self.assertTrue(nsh.verify_section(arrows, sec))
        comp = nsh.components(nobj, arrows)[0]
        self.assertEqual(nsh.holonomy(comp, arrows, 2)["fixed"], [0, 1])

    def test_control_triangle_with_swap_has_no_section_and_group_order_two(self) -> None:
        nobj, edges = nsh.GRAPHS["triangle"]
        arrows = nsh.assignment_arrows(edges, [SWAP, IDENT, IDENT])
        self.assertEqual(nsh.section_points_by_search(nobj, arrows, 2), [set()])
        comp = nsh.components(nobj, arrows)[0]
        h = nsh.holonomy(comp, arrows, 2)
        self.assertEqual((len(h["group"]), h["fixed"]), (2, []))
        self.assertFalse(nsh.product_exists(nobj, arrows, 2))


class NegativeTests(unittest.TestCase):
    def test_claimed_section_failing_one_arrow_is_refused(self) -> None:
        nobj, edges = nsh.GRAPHS["square"]
        arrows = nsh.assignment_arrows(edges, [IDENT, IDENT, IDENT, SWAP])
        self.assertFalse(nsh.verify_section(arrows, (0, 0, 0, 0)))
        self.assertTrue(nsh.verify_section(nsh.assignment_arrows(edges, [IDENT] * 4), (0, 0, 0, 0)))

    def test_arrowwise_criterion_disagrees_on_named_assignment(self) -> None:
        nobj, edges = nsh.GRAPHS["P2"]
        arrows = nsh.assignment_arrows(edges, [SWAP])
        self.assertTrue(0 in nsh.section_points_by_search(nobj, arrows, 2)[0])
        self.assertFalse(nsh.arrowwise_wrong(arrows, 0))

    def test_parity_criterion_disagrees_on_square_k3(self) -> None:
        r = nsh.analyse_hop(4, nsh.grid_graph(2, 2)[1], 3)
        self.assertTrue(r["parity_clean"])
        self.assertFalse(r["section"])

    def test_negative_block_of_run_checks(self) -> None:
        res = nsh.run_checks()
        for f in ("claimed_section_refused", "arrowwise_disagrees", "parity_disagrees"):
            self.assertTrue(res["negative"][f], f)


class CountTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.res = nsh.run_checks()

    def test_ok_and_no_disagreements(self) -> None:
        self.assertTrue(self.res["ok"], self.res["mismatches"])
        self.assertEqual(self.res["disagreements_total"], 0)
        self.assertEqual(self.res["chain_failures"], 0)
        self.assertEqual(self.res["product_agreement"]["disagreements"], 0)

    def test_every_expected_part_a_count(self) -> None:
        for key, want in nsh.EXPECTED["part_a"].items():
            for f, w in want.items():
                self.assertEqual(self.res["part_a"][key].get(f, 0), w, (key, f))

    def test_known_hand_counts(self) -> None:
        a = self.res["part_a"]
        self.assertEqual(a["square@k2"]["with_section"], 8)
        self.assertEqual(a["triangle@k3"]["without_section"], 72)
        self.assertEqual(a["P5@k3"]["assignments"], 6 ** 4)

    def test_part_b_legacy_orders(self) -> None:
        b = self.res["part_b"]
        self.assertEqual(b["ladder_2x3@k3"]["orders"], [6])
        self.assertEqual(b["ladder_2x3@k4"]["orders"], [24])
        self.assertEqual(b["square_2x2@k3"]["orders"], [3])
        self.assertEqual(b["square_plus_edge@k4"]["orders"], [1, 3, 2])
        self.assertFalse(b["star_K13@k2"]["section"])

    def test_ladder_odd_generators_depend_on_tree(self) -> None:
        self.assertEqual(self.res["odd_generators"]["ladder_2x3"][3], 8)
        self.assertEqual(self.res["odd_generators_other_tree"]["ladder_2x3"], 10)

    def test_uniform_flip(self) -> None:
        u = self.res["uniform_flip_section"]
        self.assertTrue(all(u[n] for n in ("chain_P3", "chain_P4", "chain_P5", "chain_P6",
                                           "square_2x2")))
        self.assertFalse(u["triangle_C3"])


class MutationTests(unittest.TestCase):
    def test_mutated_part_a_count_is_caught(self) -> None:
        m = copy.deepcopy(nsh.EXPECTED)
        m["part_a"]["square@k3"]["without_section"] += 1
        r = nsh.run_checks(expected=m)
        self.assertFalse(r["ok"])
        self.assertTrue(any("square@k3.without_section" in x["name"] for x in r["mismatches"]))

    def test_mutated_cost_is_caught(self) -> None:
        m = copy.deepcopy(nsh.EXPECTED)
        m["cost"] += 1
        r = nsh.run_checks(expected=m)
        self.assertFalse(r["ok"])
        self.assertTrue(any(x["name"] == "cost" for x in r["mismatches"]))

    def test_mutated_group_order_is_caught(self) -> None:
        m = copy.deepcopy(nsh.EXPECTED)
        m["part_b"]["ladder_2x3@k4"]["orders"] = [25]
        r = nsh.run_checks(expected=m)
        self.assertFalse(r["ok"])
        self.assertTrue(any(x["name"] == "part_b" for x in r["mismatches"]))


class MutationTestsTwo(unittest.TestCase):
    def test_mutated_odd_generators_is_caught(self) -> None:
        m = copy.deepcopy(nsh.EXPECTED)
        m["odd_generators"]["ladder_2x3"][3] = 10
        r = nsh.run_checks(expected=m)
        self.assertFalse(r["ok"])
        self.assertTrue(any(x["name"] == "odd_generators" for x in r["mismatches"]))

    def test_mutated_uniform_flip_is_caught(self) -> None:
        m = copy.deepcopy(nsh.EXPECTED)
        m["uniform_flip_section"]["triangle_C3"] = True
        r = nsh.run_checks(expected=m)
        self.assertFalse(r["ok"])
        self.assertTrue(any(x["name"] == "uniform_flip_section" for x in r["mismatches"]))


class EndToEnd(unittest.TestCase):
    def test_main_prints_pass(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = nsh.main([])
        out = buf.getvalue()
        self.assertEqual(code, 0)
        self.assertIn("PASS", out)
        self.assertIn("FINITE_COMPUTATION", out)


if __name__ == "__main__":
    unittest.main()
