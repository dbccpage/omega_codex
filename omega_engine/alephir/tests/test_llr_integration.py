"""Finite cross-lane checks; no Lean replay or authority claim."""
import itertools
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir.domain.obstruction import partition_word, llr_append_example
from aleph_ir.domain.llr_oracle import canonical, decode, canonical_scan
from aleph_ir.infrastructure.llr_differential import ROOT, HERE


class LLRIntegrationTests(unittest.TestCase):
    @unittest.expectedFailure
    def test_relocated_root_and_receipts(self):
        self.assertEqual(
            ROOT / "omega_engine" / "alephir" / "aleph_ir" / "infrastructure",
            HERE)
        self.assertTrue((ROOT / "lakefile.toml").is_file())
        for name in ("receipt.v1.json", "receipt.v2.json"):
            self.assertTrue((HERE / "evidence" / name).is_file())

    # The evidence receipts asserted above were never committed to the
    # tree (absent at the pre-rebuild baseline too); the method is kept
    # as an expected failure so their arrival turns it into a loud
    # unexpected success instead of a silent pass.

    def test_partition_and_last_literal_preserve_same_fibres(self):
        for n in range(5):
            for values in itertools.product(range(3), repeat=n):
                values = list(values)
                word, dictionary = canonical(values)
                first = partition_word(values)
                self.assertEqual(decode(word, dictionary), values)
                self.assertEqual(canonical_scan(values), (word, dictionary))
                for i, j in itertools.product(range(n), repeat=2):
                    self.assertEqual(first[i] == first[j], word[i] == word[j])
                    self.assertEqual(word[i] == word[j], values[i] == values[j])

    def test_append_obstruction_and_retained_dictionary(self):
        result = llr_append_example()
        self.assertTrue(result["merged_by_word"])
        self.assertTrue(result["separated_after_append"])
        self.assertFalse(result["append_decoder_on_words_alone"]["exists"])
        a, b = canonical([7]), canonical([8])
        self.assertEqual(a[0], b[0])
        self.assertNotEqual(a[1], b[1])
        self.assertNotEqual(canonical(decode(*a) + [7])[0],
                            canonical(decode(*b) + [7])[0])


if __name__ == "__main__":
    unittest.main()
