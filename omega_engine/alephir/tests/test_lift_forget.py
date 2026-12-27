import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from aleph_ir.domain.lift_forget import (
    FINITELY_CHECKED,
    GOVERNING_SENTENCE,
    carrier_demand,
    fiber_of_report,
    forget_decision,
    lift_decision,
    seek_lift_witness,
)
from aleph_ir.domain.refine import block_index, refines

CLAIM_WORDS = {
    "PROVED",
    "FINITELY CHECKED",
    "MEASURED",
    "CONJECTURED",
    "REFUTED",
    "OPEN",
}


def _one_status(result):
    if result.status not in CLAIM_WORDS:
        raise AssertionError(result.status)
    return result.status


def _same_block(partition, left, right):
    index = block_index(partition)
    return index[left] == index[right]


class TestLiftForget(unittest.TestCase):
    def test_five_fiber_outcomes_from_an_empty_start(self):
        unknown = fiber_of_report(("a", "b"), None, "y")
        empty = fiber_of_report(("a", "b"), lambda item: "no", "y")
        singleton = fiber_of_report(
            ("a", "b"),
            lambda item: "y" if item == "a" else "n",
            "y",
        )
        multiple = fiber_of_report(
            ("a", "b", "c"),
            lambda item: "y" if item in ("a", "b") else "n",
            "y",
        )
        equivalent = fiber_of_report(
            ("p", "q"),
            lambda item: "y",
            "y",
            equivalence=lambda left, right: True,
        )
        mixed = fiber_of_report(
            ("a", "b", "c"),
            lambda item: "y",
            "y",
            equivalence=lambda left, right: {left, right} <= {"a", "b"} or left == right,
        )
        for result in (unknown, empty, singleton, multiple, equivalent, mixed):
            self.assertEqual(_one_status(result), FINITELY_CHECKED)
            self.assertNotEqual(result.status, "PROVED")
        print(
            "fiber",
            unknown.outcome,
            "examined",
            unknown.examined,
            "elements",
            unknown.elements,
            "selected",
            unknown.selected,
        )
        print(
            "fiber",
            empty.outcome,
            "examined",
            empty.examined,
            "elements",
            empty.elements,
            "selected",
            empty.selected,
        )
        print(
            "fiber",
            singleton.outcome,
            "elements",
            singleton.elements,
            "selected",
            singleton.selected,
        )
        print(
            "fiber",
            multiple.outcome,
            "elements",
            multiple.elements,
            "selected",
            multiple.selected,
            "obstruction",
            multiple.obstruction,
        )
        print(
            "fiber",
            equivalent.outcome,
            "elements",
            equivalent.elements,
            "selected",
            equivalent.selected,
        )
        print(
            "fiber",
            mixed.outcome,
            "elements",
            mixed.elements,
            "selected",
            mixed.selected,
            "obstruction",
            mixed.obstruction,
        )
        print("governing", GOVERNING_SENTENCE)
        self.assertEqual(unknown.outcome, "unknown")
        self.assertEqual(empty.outcome, "empty")
        self.assertNotEqual(unknown.outcome, empty.outcome)
        self.assertEqual(unknown.elements, ())
        self.assertIsNone(unknown.selected)
        self.assertFalse(unknown.examined)
        self.assertTrue(empty.examined)
        self.assertIsNone(empty.selected)
        self.assertEqual(singleton.outcome, "singleton")
        self.assertEqual(singleton.selected, "a")
        self.assertEqual(singleton.elements, ("a",))
        self.assertEqual(multiple.outcome, "multiple")
        self.assertEqual(multiple.elements, ("a", "b"))
        self.assertIsNone(multiple.selected)
        self.assertEqual(multiple.obstruction, (("a",), ("b",)))
        self.assertEqual(equivalent.outcome, "equivalent")
        self.assertEqual(equivalent.elements, ("p", "q"))
        self.assertIsNone(equivalent.selected)
        self.assertIsNone(equivalent.obstruction)
        self.assertEqual(equivalent.classes, (("p", "q"),))
        self.assertEqual(mixed.outcome, "multiple")
        self.assertEqual(mixed.elements, ("a", "b", "c"))
        self.assertIsNone(mixed.selected)
        self.assertEqual(mixed.obstruction, (("a", "b"), ("c",)))

    def test_forget_refused_when_a_continuation_separates(self):
        carrier = ["a", "b", "c"]
        readouts = {"obs": {"a": 0, "b": 0, "c": 1}}
        step = {"step": {"a": "c", "b": "b", "c": "c"}}
        refused = forget_decision("a", "b", carrier, readouts, step)
        print(
            "forget refused",
            "permitted",
            refused.permitted,
            "word",
            refused.word,
            "status",
            refused.status,
        )
        self.assertEqual(_one_status(refused), FINITELY_CHECKED)
        self.assertFalse(refused.permitted)
        self.assertEqual(refused.word, ("step",))
        initial = forget_decision("a", "c", carrier, readouts, step)
        self.assertFalse(initial.permitted)
        self.assertEqual(initial.word, ())

    def test_forget_permitted_when_every_continuation_agrees(self):
        carrier = ["a", "b"]
        readouts = {"obs": {"a": 0, "b": 0}}
        stay = {"stay": {"a": "a", "b": "b"}}
        permitted = forget_decision("a", "b", carrier, readouts, stay)
        print(
            "forget permitted",
            "permitted",
            permitted.permitted,
            "word",
            permitted.word,
            "status",
            permitted.status,
        )
        self.assertEqual(_one_status(permitted), FINITELY_CHECKED)
        self.assertTrue(permitted.permitted)
        self.assertIsNone(permitted.word)

    def test_partial_transition_is_not_a_permitted_forget(self):
        carrier = ["a", "b"]
        readouts = {"obs": {"a": 0, "b": 0}}
        partial = {"step": {"a": None, "b": "b"}}
        with self.assertRaises(ValueError):
            forget_decision("a", "b", carrier, readouts, partial)
        print("forget partial refused=True")

    def test_no_lift_when_no_witness_compels_one(self):
        carrier = ["a", "b"]
        readouts = {"obs": {"a": 0, "b": 0}}
        stay = {"stay": {"a": "a", "b": "b"}}
        witness = seek_lift_witness("a", "b", carrier, readouts, stay)
        decision = lift_decision(witness)
        print(
            "lift uncompelled",
            "witness",
            witness,
            "performed",
            decision.performed,
            "compelled",
            decision.compelled,
            "status",
            decision.status,
        )
        self.assertIsNone(witness)
        self.assertFalse(decision.performed)
        self.assertFalse(decision.compelled)
        self.assertIsNone(decision.witness)
        self.assertEqual(_one_status(decision), FINITELY_CHECKED)
        self.assertNotEqual(decision.status, "PROVED")

    def test_compelled_lift_retains_the_witness_and_is_performed(self):
        carrier = ["a", "b", "c"]
        readouts = {"obs": {"a": 0, "b": 0, "c": 1}}
        step = {"step": {"a": "c", "b": "b", "c": "c"}}
        witness = seek_lift_witness("a", "b", carrier, readouts, step)
        decision = lift_decision(witness)
        print(
            "lift compelled",
            "word",
            None if witness is None else witness.word,
            "performed",
            decision.performed,
            "compelled",
            decision.compelled,
        )
        self.assertIsNotNone(witness)
        self.assertEqual(witness.word, ("step",))
        self.assertTrue(decision.performed)
        self.assertTrue(decision.compelled)
        self.assertIs(decision.witness, witness)
        self.assertEqual(_one_status(decision), FINITELY_CHECKED)

    def test_same_carrier_split_is_discharged_by_refinement(self):
        carrier = ["a", "b", "c"]
        readouts = {"obs": {"a": 0, "b": 0, "c": 1}}
        step = {"step": {"a": "c", "b": "b", "c": "c"}}
        demand = carrier_demand(carrier, readouts, step)
        print(
            "same-carrier",
            "discharged",
            demand.discharged,
            "needs_new_carrier",
            demand.needs_new_carrier,
            "split",
            demand.split,
            "prior",
            demand.prior_partition,
            "partition",
            demand.partition,
            "coarser_reading",
            demand.coarser_reading,
            "status",
            demand.status,
        )
        self.assertEqual(_one_status(demand), FINITELY_CHECKED)
        self.assertTrue(demand.discharged)
        self.assertFalse(demand.needs_new_carrier)
        self.assertTrue(demand.split)
        self.assertTrue(_same_block(demand.prior_partition, "a", "b"))
        self.assertFalse(_same_block(demand.partition, "a", "b"))
        self.assertTrue(refines(demand.partition, demand.prior_partition))
        self.assertTrue(demand.coarser_reading)
        self.assertNotEqual(demand.status, "PROVED")

    def test_outside_carrier_value_is_not_invented_by_a_split(self):
        carrier = ["a", "b", "c"]
        readouts = {"obs": {"a": 0, "b": 0, "c": 1}}
        step = {"step": {"a": "c", "b": "b", "c": "c"}}
        demand = carrier_demand(carrier, readouts, step, demanded="z")
        print(
            "outside-carrier",
            "discharged",
            demand.discharged,
            "needs_new_carrier",
            demand.needs_new_carrier,
            "split",
            demand.split,
            "partition",
            demand.partition,
            "z-in-blocks",
            any("z" in block for block in demand.partition),
            "status",
            demand.status,
        )
        self.assertEqual(_one_status(demand), FINITELY_CHECKED)
        self.assertFalse(demand.discharged)
        self.assertTrue(demand.needs_new_carrier)
        self.assertFalse(demand.split)
        self.assertFalse(demand.coarser_reading)
        self.assertEqual(demand.partition, demand.prior_partition)
        self.assertTrue(_same_block(demand.partition, "a", "b"))
        self.assertFalse(any("z" in block for block in demand.partition))
        self.assertNotEqual(demand.status, "PROVED")


if __name__ == "__main__":
    unittest.main()
