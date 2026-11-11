import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "check_identification_undo_census", ROOT / "scripts" / "check_identification_undo_census.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

RESULT = mod.run_checks()


class IdentificationUndoCensus(unittest.TestCase):
    def test_control(self):
        self.assertTrue(all(mod.controls().values()))
        self.assertEqual(mod.do_identify(mod.TWO_EMPTY, 0, 1), mod.ONE_TERM)

    def test_negative_cases_refused(self):
        neg = mod.negatives()
        self.assertTrue(neg)
        self.assertTrue(all(neg.values()), neg)

    def test_wrong_criterion_named_instance(self):
        g = mod.ONE_BARE
        self.assertTrue(mod.undone_by_search(g, 0, 1))
        self.assertFalse(mod.wrong_both_bare(g, 0, 1))

    def test_bad_restoration_refused(self):
        claim = (2, ((0, 0, 0),))
        self.assertIsNone(mod.find_witness(mod.TWO_BETWEEN, claim))

    def test_counts_match_expected(self):
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])
        for key, want in mod.EXPECTED.items():
            self.assertEqual(RESULT[key], want, key)

    def test_no_disagreements_and_exclusive(self):
        for key in ("disagreements", "not_exclusive", "not_covered", "argument_order_differences",
                    "relation_exchange_differences",
                    "exact_undo_without_bare", "additions_not_nothing_left",
                    "removals_not_clearable"):
            self.assertEqual(RESULT[key], 0, key)
        self.assertEqual(RESULT["relation_exchange_instances"], RESULT["instances"])
        self.assertEqual(RESULT["undone"] + RESULT["not_undone"], RESULT["instances"])
        self.assertEqual(RESULT["clearable"] + RESULT["uncleared"] + RESULT["nothing_left"],
                         RESULT["instances"])

    def test_exchange_relations(self):
        g = (2, ((0, 0, 1), (1, 1, 1)))
        self.assertEqual(mod.exchange_relations(g), (2, ((0, 1, 1), (1, 0, 1))))
        self.assertEqual(mod.exchange_relations(mod.exchange_relations(g)), g)

    def test_main(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = mod.main()
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())
        self.assertIn("FINITE_COMPUTATION", buf.getvalue())

    def test_mutation(self):
        for key in ("undone", "argument_order_differences", "relation_exchange_instances",
                    "renamings_tried"):
            mutated = dict(mod.EXPECTED)
            mutated[key] += 1
            r = mod.run_checks(expected=mutated)
            self.assertFalse(r["ok"])
            self.assertTrue(any(m.get("count") == key for m in r["mismatches"]))


if __name__ == "__main__":
    unittest.main()
