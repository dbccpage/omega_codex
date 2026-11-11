"""Tests for scripts/check_two_relation_counts.py. FINITE_COMPUTATION on declared bounds."""
from __future__ import annotations

import copy
import importlib.util
import io
import itertools
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_two_relation_counts.py"
spec = importlib.util.spec_from_file_location("check_two_relation_counts", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RESULT = m.run_checks()


class Controls(unittest.TestCase):
    def test_two_witnesses_both_accepted(self):
        t = m.symmetric_pair()
        rep, _ = m.joint_min(t, 2)
        self.assertEqual(rep, t)
        self.assertTrue(m.replay_joint(t, 2, rep, (0, 1)))
        self.assertTrue(m.replay_joint(t, 2, rep, (1, 0)))

    def test_hand_answer(self):
        asym = ((1, 0, 0, 0), (0, 0, 0, 0))
        self.assertEqual(m.joint_min(asym, 2), (((0, 0, 0, 1), (0, 0, 0, 0)), (1, 0)))

    def test_wrong_witness_refused(self):
        asym = ((1, 0, 0, 0), (0, 0, 0, 0))
        rep, _ = m.joint_min(asym, 2)
        self.assertFalse(m.replay_joint(asym, 2, rep, (0, 1)))
        self.assertFalse(m.replay_joint(asym, 2, rep, (0, 0)))

    def test_wrong_representative_refused(self):
        asym = ((1, 0, 0, 0), (0, 0, 0, 0))
        self.assertFalse(m.replay_joint(asym, 2, ((0, 0, 1, 1), (0, 0, 0, 0)), (1, 0)))
        self.assertFalse(m.replay_joint(asym, 2, asym, (0, 1)))  # valid image, not least

    def test_all_witnesses_reproduce_or_refuse_on_n3(self):
        t = ((1, 0, 0, 0, 1, 0, 0, 0, 1), (0, 1, 0, 0, 0, 1, 1, 0, 0))
        rep, _ = m.joint_min(t, 3)
        for p in itertools.permutations(range(3)):
            img = tuple(m.permute_table(x, 3, p) for x in t)
            self.assertEqual(m.replay_joint(t, 3, rep, p), img == rep)

    def test_script_flags(self):
        for k in ("control_two_witnesses_accepted", "neg_wrong_witness_refused",
                  "neg_wrong_representative_refused", "neg_nonminimal_representative_refused",
                  "neg_wrong_closed_form_disagrees", "neg_product_is_not_count"):
            self.assertTrue(RESULT[k], k)


class Counts(unittest.TestCase):
    def test_overall_ok(self):
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])

    def test_each_count_against_expected(self):
        for k, want in m.EXPECTED.items():
            self.assertEqual(RESULT[k], want, k)

    def test_no_disagreements(self):
        self.assertEqual(RESULT["disagreements_canonical_vs_burnside"], 0)
        self.assertEqual(RESULT["disagreements_closed_form"], 0)

    def test_first_difference_20_vs_16(self):
        self.assertEqual((RESULT["two_n2"][2], RESULT["product_n2"][2]), (20, 16))

    def test_binomial_sequences(self):
        self.assertEqual(RESULT["one_term_sequences_binomial_disagreements"], 0)


class Mutation(unittest.TestCase):
    def _mutate(self, key, idx=None):
        ex = copy.deepcopy(m.EXPECTED)
        if idx is None:
            ex[key] += 1
        elif isinstance(idx, str):
            ex[key][idx] += 1
        else:
            ex[key][idx] += 1
        r = m.run_checks(expected=ex)
        self.assertFalse(r["ok"])
        self.assertTrue(any(s.startswith(key + ":") for s in r["mismatches"]))

    def test_two_n2(self):
        self._mutate("two_n2", 2)

    def test_rounds(self):
        self._mutate("rounds_le2_terms", 4)

    def test_sequences(self):
        self._mutate("one_term_sequences", "1,1")

    def test_disagreement_count(self):
        self._mutate("disagreements_closed_form")


class EndToEnd(unittest.TestCase):
    def test_main(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = m.main([])
        out = buf.getvalue()
        self.assertEqual(rc, 0)
        self.assertIn("PASS", out)
        self.assertIn("FINITE_COMPUTATION", out)

    def test_subprocess(self):
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True,
                           encoding="utf-8", timeout=120)
        self.assertEqual(p.returncode, 0)
        self.assertIn("PASS", p.stdout)


if __name__ == "__main__":
    unittest.main()
