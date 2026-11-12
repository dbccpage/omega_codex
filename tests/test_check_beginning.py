"""Tests for scripts/check_beginning.py. FINITE_COMPUTATION on carriers of size at most 3."""
from __future__ import annotations

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_beginning.py"
spec = importlib.util.spec_from_file_location("check_beginning", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


class BeginningCheckTests(unittest.TestCase):
    def test_run_passes(self):
        res = m.run_checks()
        self.assertTrue(res["ok"], res["mismatches"])
        self.assertEqual(res["label"], "FINITE_COMPUTATION")

    def test_counts(self):
        res = m.run_checks()
        self.assertEqual((res["quivers"], res["supported_quivers"]), (112, 54))
        self.assertEqual((res["quiver_map_pairs"], res["quiver_map_pairs_with_injective_map"],
                          res["pairs_where_a_loop_is_made"],
                          res["pairs_where_an_injective_map_makes_a_loop"]),
                         (3532, 712, 816, 0))
        self.assertEqual((res["pointed_relations"],
                          res["targets_where_one_occurrence_has_not_exactly_one_map"],
                          res["targets_where_two_occurrences_have_not_exactly_one_map"]),
                         (2337, 0, 2323))
        self.assertEqual((res["maps_from_two_occurrences_into_both_edges"],
                          res["maps_from_two_occurrences_into_one_edge"]), (2, 1))
        self.assertEqual((res["models_of_the_bill"], res["models_with_a_third_place"],
                          res["models_with_a_second_edge"]), (196, 192, 188))
        self.assertEqual((res["strictly_raising_pairs"], res["not_lowering_pairs"],
                          res["not_lowering_pairs_with_a_loop"]), (102, 4287, 3771))

    def test_main_prints_pass(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertTrue(buf.getvalue().rstrip().endswith("PASS"))

    def test_ends_that_forget_the_target_are_refused(self):
        # only sources count as ends: a related place is then no end
        source_only = lambda s, t, v: any(s[o] == v for o in range(len(s)))
        with mock.patch.object(m, "is_end", source_only):
            self.assertFalse(m.run_checks()["ok"])

    def test_gluing_that_forgets_the_end_bit_is_refused(self):
        with mock.patch.object(m, "glue", lambda s, t, end: s[end[0]]):
            self.assertFalse(m.run_checks()["ok"])

    def test_classes_that_glue_nothing_are_refused(self):
        # every end its own class: two glued ends then reach one place from two classes
        with mock.patch.object(m, "glue_classes", lambda s, t: [[e] for e in m.all_ends(len(s))]):
            self.assertFalse(m.run_checks()["ok"])

    def test_support_that_accepts_everything_is_refused(self):
        with mock.patch.object(m, "supported", lambda s, t, n: True):
            self.assertFalse(m.run_checks()["ok"])

    def test_every_map_counted_as_injective_is_refused(self):
        # a merging map then has to keep the relation, and it does not
        with mock.patch.object(m, "is_injective", lambda j: True):
            self.assertFalse(m.run_checks()["ok"])

    def test_loop_detector_that_sees_nothing_is_refused(self):
        with mock.patch.object(m, "has_loop", lambda rel: False):
            self.assertFalse(m.run_checks()["ok"])

    def test_morphisms_that_ignore_the_relation_are_refused(self):
        with mock.patch.object(m, "preserves", lambda f, a, b: True):
            self.assertFalse(m.run_checks()["ok"])

    def test_shared_ends_are_refused(self):
        # both ends of an occurrence are the same end: the object gains a loop
        with mock.patch.object(m, "end_t", lambda o: (o, False)):
            self.assertFalse(m.run_checks()["ok"])

    def test_reversed_pointing_is_refused(self):
        # pointed from the target end to the source end: the asserted pair is not related
        def reversed_object(count):
            points, rel, a, b = original(count)
            return points, rel, b, a
        original = m.own_ends_object
        with mock.patch.object(m, "own_ends_object", reversed_object):
            self.assertFalse(m.run_checks()["ok"])

    def test_both_ways_test_that_sees_nothing_is_refused(self):
        with mock.patch.object(m, "related_both_ways", lambda rel: False):
            self.assertFalse(m.run_checks()["ok"])

    def test_weak_rise_in_place_of_strict_rise_is_refused(self):
        # "does not lower" admits loops, so the one-way conclusion fails
        with mock.patch.object(m, "strictly_raises", m.does_not_lower):
            self.assertFalse(m.run_checks()["ok"])

    def test_strict_rise_in_place_of_weak_rise_changes_the_counts(self):
        with mock.patch.object(m, "does_not_lower", m.strictly_raises):
            self.assertFalse(m.run_checks()["ok"])

    def test_smaller_carrier_changes_the_counts(self):
        with mock.patch.object(m, "PLACE_SIZES", (1, 2)):
            self.assertFalse(m.run_checks()["ok"])

    def test_one_occurrence_only_changes_the_counts(self):
        with mock.patch.object(m, "OCCURRENCE_COUNTS", (1,)):
            self.assertFalse(m.run_checks()["ok"])


if __name__ == "__main__":
    unittest.main()
