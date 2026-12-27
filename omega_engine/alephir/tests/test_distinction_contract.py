import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from aleph_ir.domain.distinction_contract import (
    AdmissionLog,
    constant_observation_classes,
    constant_pair,
    delay_system,
    integer_nmi,
    judgment_identity,
    minimum_separating_length,
    nat_and_bool_bodies,
    published_pair_lists,
    syntax_identity,
    ten_filter_pairs,
    transition_outcome,
)

CLAIM_WORDS = {
    "PROVED",
    "FINITELY CHECKED",
    "MEASURED",
    "CONJECTURED",
    "REFUTED",
    "OPEN",
}


def _one_status(result):
    names = [name for name in ("status",) if hasattr(result, name)]
    if names != ["status"]:
        raise AssertionError(f"expected one status field, found {names}")
    if result.status not in CLAIM_WORDS:
        raise AssertionError(result.status)
    return result.status


class TestDistinctionContract(unittest.TestCase):
    def test_published_nmi_scores(self):
        expected = {
            "perfect": 10000,
            "collapse": 0,
            "oversplit": 6667,
            "noisy": 6190,
        }
        for name, pairs in published_pair_lists():
            score = integer_nmi(pairs)
            print(f"nmi {name} {score.basis_points} {score.status} {score.marker}")
            self.assertEqual(_one_status(score), "MEASURED")
            self.assertEqual(score.marker, "measured")
            self.assertEqual(score.basis_points, expected[name])
            self.assertNotEqual(score.status, "PROVED")

    def test_constant_gold_label_is_unscored(self):
        score = integer_nmi(ten_filter_pairs())
        print(f"nmi filter {score.basis_points} {score.status} {score.marker}")
        self.assertEqual(_one_status(score), "FINITELY CHECKED")
        self.assertIn(score.marker, ("degenerate", "unscored"))
        self.assertIsNone(score.basis_points)
        self.assertNotEqual(score.basis_points, 10000)

    def test_conflict_keeps_both_sides(self):
        log = AdmissionLog()
        self.assertEqual(log.successor_results("src", "step"), ())
        self.assertIsNone(log.admit_successor("src", "step", "left", "fff"))
        conflict = log.admit_successor("src", "step", "right", "aaa")
        sides = log.successor_results("src", "step")
        print(
            "successor",
            tuple(side[0] for side in sides),
            log.chosen_by_smaller_digest("src", "step"),
            conflict.status,
        )
        self.assertEqual({side[0] for side in sides}, {"left", "right"})
        self.assertEqual({side[1] for side in sides}, {"fff", "aaa"})
        self.assertIsNone(log.chosen_by_smaller_digest("src", "step"))
        self.assertEqual(conflict.left, ("left", "fff"))
        self.assertEqual(conflict.right, ("right", "aaa"))
        self.assertEqual(_one_status(conflict), "FINITELY CHECKED")

        self.assertIsNone(log.admit_report("expr", 1, "occ-left"))
        report = log.admit_report("expr", 99, "occ-right")
        reports = log.report_results("expr")
        print(
            "report",
            tuple(side[0] for side in reports),
            log.chosen_by_larger_report_id("expr"),
            report.status,
        )
        self.assertEqual({side[0] for side in reports}, {1, 99})
        self.assertIsNone(log.chosen_by_larger_report_id("expr"))
        self.assertEqual(report.left[0], 1)
        self.assertEqual(report.right[0], 99)
        self.assertEqual(_one_status(report), "FINITELY CHECKED")

    def test_nat_and_bool_share_syntax_and_differ_as_judgments(self):
        nat_body, bool_body = nat_and_bool_bodies()
        same = syntax_identity(nat_body) == syntax_identity(bool_body)
        nat_judgment = judgment_identity(nat_body, "Nat")
        bool_judgment = judgment_identity(bool_body, "Bool")
        print("syntax", syntax_identity(nat_body), "judgments", nat_judgment, bool_judgment)
        self.assertTrue(same)
        self.assertEqual(syntax_identity(nat_body), ("bvar", 0))
        self.assertNotEqual(nat_judgment, bool_judgment)
        self.assertEqual(nat_judgment[0], bool_judgment[0])
        self.assertEqual(nat_judgment[2], "Nat")
        self.assertEqual(bool_judgment[2], "Bool")

    def test_defined_refused_and_unknown_stay_distinct(self):
        table = {
            ("a", "step"): ("defined", "b"),
            ("a", "stop"): ("refused", "examined-absent"),
        }
        defined = transition_outcome(table, "a", "step")
        refused = transition_outcome(table, "a", "stop")
        unknown = transition_outcome(table, "a", "missing")
        print(
            "outcomes",
            defined.kind, defined.payload,
            refused.kind, refused.payload,
            unknown.kind, unknown.payload,
        )
        self.assertEqual(defined.kind, "defined")
        self.assertEqual(defined.payload, "b")
        self.assertEqual(refused.kind, "refused")
        self.assertEqual(unknown.kind, "unknown")
        self.assertIsNone(unknown.payload)
        self.assertNotEqual(unknown.payload, "a")
        self.assertEqual(
            {defined.kind, refused.kind, unknown.kind},
            {"defined", "refused", "unknown"},
        )
        for outcome in (defined, refused, unknown):
            self.assertEqual(_one_status(outcome), "FINITELY CHECKED")
            self.assertNotEqual(outcome.status, "PROVED")

    def test_constant_observation_has_one_class(self):
        carrier, _observation, operations, left, right = constant_pair()
        result = constant_observation_classes(carrier, operations)
        print(
            "constant",
            result.class_count,
            result.created_first_distinction,
            result.status,
        )
        self.assertEqual(_one_status(result), "FINITELY CHECKED")
        self.assertEqual(result.class_count, 1)
        self.assertFalse(result.created_first_distinction)
        self.assertNotEqual(result.status, "PROVED")
        carrier, observation, operations, left, right = constant_pair()
        separation = minimum_separating_length(
            carrier, observation, operations, left, right)
        print("constant-separation", separation.length, separation.separated, separation.status)
        self.assertIsNone(separation.length)
        self.assertFalse(separation.separated)
        self.assertEqual(_one_status(separation), "FINITELY CHECKED")

    def test_separating_lengths_one_through_eight(self):
        for depth in range(1, 9):
            carrier, observation, operations, left, right = delay_system(depth)
            found = minimum_separating_length(
                carrier, observation, operations, left, right)
            print(
                "depth", depth, found.length, found.word, found.status,
            )
            self.assertEqual(_one_status(found), "FINITELY CHECKED")
            self.assertNotEqual(found.status, "PROVED")
            self.assertTrue(found.separated)
            self.assertEqual(found.length, depth)
            self.assertEqual(len(found.word), depth)
            self._walk_certificate(
                observation, operations, left, right, found.word)

    def _walk_certificate(self, observation, operations, left, right, word):
        state_left, state_right = left, right
        self.assertEqual(observation[state_left], observation[state_right])
        for index, name in enumerate(word):
            state_left = operations[name][state_left]
            state_right = operations[name][state_right]
            agree = observation[state_left] == observation[state_right]
            self.assertEqual(agree, index < len(word) - 1)
