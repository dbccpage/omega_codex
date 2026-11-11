"""Tests for scripts/check_pointing_floor.py. FINITE_COMPUTATION on carriers of size at most 3."""
from __future__ import annotations

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_pointing_floor.py"
spec = importlib.util.spec_from_file_location("check_pointing_floor", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


class PointingFloorCheckTests(unittest.TestCase):
    def test_run_passes(self):
        res = m.run_checks()
        self.assertTrue(res["ok"], res["mismatches"])
        self.assertEqual(res["label"], "FINITE_COMPUTATION")

    def test_counts(self):
        res = m.run_checks()
        self.assertEqual((res["pointed_pairs"], res["quivers"], res["partner_maps"]),
                         (14, 112, 32))
        self.assertEqual((res["one_way_pointed_relations_on_two"],
                          res["of_which_without_loop"]), (4, 1))
        self.assertEqual((res["morphisms_first_to_second_pointing"],
                          res["morphisms_second_to_first_pointing"],
                          res["morphisms_first_pointing_to_itself"]), (0, 0, 1))
        self.assertEqual((res["free_involutions_on_three"], res["free_maps_on_three"]), (0, 8))

    def test_main_prints_pass(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertTrue(buf.getvalue().rstrip().endswith("PASS"))

    def test_symmetric_edge_is_refused(self):
        # the pair together with its reverse is no longer least and no longer one-way
        with mock.patch.object(m, "edge", lambda a, b: frozenset({(a, b), (b, a)})):
            self.assertFalse(m.run_checks()["ok"])

    def test_loop_detector_that_sees_nothing_is_refused(self):
        with mock.patch.object(m, "has_loop", lambda rel: False):
            self.assertFalse(m.run_checks()["ok"])

    def test_morphisms_that_ignore_the_relation_are_refused(self):
        # every map counts as a morphism: the self-morphism count is no longer 1
        with mock.patch.object(m, "preserves", lambda f, a, b: True):
            self.assertFalse(m.run_checks()["ok"])

    def test_gluing_that_forgets_the_end_bit_is_refused(self):
        with mock.patch.object(m, "glue", lambda s, t, end: s[end[0]]):
            self.assertFalse(m.run_checks()["ok"])

    def test_deck_that_fixes_every_end_is_refused(self):
        with mock.patch.object(m, "deck", lambda end: end):
            self.assertFalse(m.run_checks()["ok"])

    def test_shared_ends_are_refused(self):
        # both ends of a token are the same end: the unshared-ends relation gains a loop
        with mock.patch.object(m, "end_t", lambda o: (o, False)):
            self.assertFalse(m.run_checks()["ok"])

    def test_symmetry_test_that_accepts_everything_is_refused(self):
        with mock.patch.object(m, "is_symmetric", lambda rel: True):
            self.assertFalse(m.run_checks()["ok"])

    def test_direction_counts(self):
        self.assertEqual(m.run_checks()["quivers_differing_from_reverse"], 84)

    def test_relation_that_forgets_the_direction_is_refused(self):
        # a quiver relation closed under converse: forward and reverse no longer differ
        sym = lambda s, t: frozenset((s[o], t[o]) for o in range(len(s))) | \
            frozenset((t[o], s[o]) for o in range(len(s)))
        with mock.patch.object(m, "q_rel", sym):
            self.assertFalse(m.run_checks()["ok"])

    def test_half_relation_that_keeps_the_direction_is_refused(self):
        with mock.patch.object(m, "deck_half_rel", lambda s, t: m.q_rel(s, t)):
            self.assertFalse(m.run_checks()["ok"])

    def test_larger_carrier_changes_the_counts(self):
        with mock.patch.object(m, "CARRIER_SIZES", (1, 2)):
            self.assertFalse(m.run_checks()["ok"])


if __name__ == "__main__":
    unittest.main()
