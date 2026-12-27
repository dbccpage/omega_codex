"""Exact checks for the triangle obstruction and the seven LLR candidates."""

import unittest

from aleph_ir.domain.cochain_obstruction import check


class TestFiniteLiftObstruction(unittest.TestCase):
    def test_local_lifts_do_not_give_a_global_potential(self):
        report = check()
        circulation = report["circulation"]
        self.assertTrue(circulation["every_edge_has_a_local_lift"])
        self.assertIsNone(circulation["global_potential"])
        self.assertEqual(circulation["cycle_residual"], 3)
        self.assertEqual(report["cocycle"]["potential"], (0, 1, 2))
        self.assertEqual(report["distinct_from_reference"], 7)
        self.assertTrue(report["divergence"]["last_literal_is_not_the_residual"])
        self.assertFalse(report["divergence"]["uncompelled_lift_performed"])
        shifted = report["index_translation"]
        self.assertEqual(shifted["anchored_edges"], (-2, 1, 1))
        self.assertFalse(shifted["identity_index_agrees"])
        self.assertTrue(shifted["rotate_left_agrees"])


if __name__ == "__main__":
    unittest.main()
