import unittest
from aleph_ir.distinctions import quotient_checker as checker
from aleph_ir.distinctions.adapter import System, coarsest_partition
from aleph_ir.entrypoints.distinctions_replay import build_receipt, fixture, verify_receipt


class AdapterTests(unittest.TestCase):
    def test_exact_readouts(self):
        s = System(["a", "b"], [], {}, {"a": 1, "b": True},
                   {"a": False, "b": False})
        self.assertEqual(coarsest_partition(s), (("a",), ("b",)))

    def test_delimiter_names(self):
        states = ["a|b", "a"]
        letters = ["c", "b|c"]
        s = System(states, letters, {(x, a): x for x in states for a in letters},
                   {"a|b": (1, True), "a": (True, 1)},
                   {x: False for x in states})
        self.assertEqual(coarsest_partition(s), (("a",), ("a|b",)))

    def test_external_input_binding(self):
        receipt = build_receipt()
        self.assertTrue(verify_receipt(fixture(), receipt)[0])
        self.assertFalse(verify_receipt(fixture(True), receipt)[0])

    def test_malformed_transition(self):
        obj = fixture()
        obj["operations"][0]["transitions"]["a"] = []
        with self.assertRaises(checker.Reject):
            checker.check_system(obj)


if __name__ == "__main__":
    unittest.main()
