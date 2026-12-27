"""Tests for marked.py. Stdlib unittest; exact comparisons only.

Fibre comparisons use explicit suffix enumeration from the definition
(K of x++z) and never consult the marked candidate to build the
reference partition.
"""
import unittest
from itertools import combinations

from aleph_ir.distinctions.marked import (UndeterminedAppend, all_words, decode_marked, fibres,
                    first_labels, k_from_marked, k_relation, last_labels,
                    marked_append, marked_append_fresh_unprobed,
                    marked_report, merged_pairs, relation_of_labels,
                    singleton_profile, suffix_profile)

A3 = frozenset({7, 8, 9})
INPUTS = all_words(A3, 4)          # 121 words, lengths 0..4
assert len(INPUTS) == 121


def subsets(A):
    A = sorted(A)
    for r in range(len(A) + 1):
        for c in combinations(A, r):
            yield frozenset(c)


class TestPresentations(unittest.TestCase):
    def test_example_797(self):
        x = (7, 9, 7)
        self.assertEqual(k_relation(x), (3, (frozenset({0, 2}), frozenset({1}))))
        self.assertEqual(first_labels(x), (0, 1, 0))
        self.assertEqual(last_labels(x), (2, 1, 2))
        # Same relation, different tuples: compare relations, not tuples
        # across conventions.
        self.assertEqual(relation_of_labels(first_labels(x)), k_relation(x))
        self.assertEqual(relation_of_labels(last_labels(x)), k_relation(x))
        self.assertNotEqual(first_labels(x), last_labels(x))

    def test_empty_word(self):
        self.assertEqual(k_relation(()), (0, ()))
        self.assertEqual(first_labels(()), ())
        self.assertEqual(last_labels(()), ())
        for P in subsets(A3):
            self.assertEqual(marked_report((), P), ())
            self.assertEqual(singleton_profile((), P)[0], (0, ()))

    def test_length_retained(self):
        # K distinguishes lengths even with identical class shape.
        self.assertNotEqual(k_relation((7,)), k_relation((7, 7)))
        self.assertNotEqual(k_relation(()), k_relation((7,)))

    def test_presentations_agree_on_all_inputs(self):
        for x in INPUTS:
            self.assertEqual(relation_of_labels(first_labels(x)), k_relation(x))
            self.assertEqual(relation_of_labels(last_labels(x)), k_relation(x))


class TestMarkedEncoding(unittest.TestCase):
    def test_canonical_examples(self):
        self.assertEqual(marked_report((7, 9, 7), {7}),
                         (('P', 7), ('U', 0), ('P', 7)))
        self.assertEqual(marked_report((8, 9, 8), {7}),
                         (('U', 0), ('U', 1), ('U', 0)))
        self.assertEqual(marked_report((8, 9, 8), {8, 9}),
                         (('P', 8), ('P', 9), ('P', 8)))

    def test_k_from_marked(self):
        for P in subsets(A3):
            for x in INPUTS:
                self.assertEqual(k_from_marked(marked_report(x, P)), k_relation(x))

    def test_renaming_unprobed_preserves_report(self):
        # Permute unprobed letters, fix probed identity: report unchanged.
        for P in subsets(A3):
            unprobed = sorted(A3 - P)
            if len(unprobed) < 2:
                continue
            swap = {unprobed[0]: unprobed[1], unprobed[1]: unprobed[0]}
            for x in INPUTS:
                y = tuple(swap.get(a, a) for a in x)
                self.assertEqual(marked_report(y, P), marked_report(x, P))
                # ... and the two words are ~_P equivalent (suffix check).
                self.assertEqual(suffix_profile(y, P, 3), suffix_profile(x, P, 3))

    def test_renaming_probed_does_not_preserve(self):
        # Probe identity is load-bearing: renaming a probed literal to an
        # unprobed one changes the report in general.
        self.assertNotEqual(marked_report((7,), {7}), marked_report((8,), {7}))

    def test_reordered_occurrences(self):
        # Same multiset, different order: reports differ as position data.
        P = {7}
        self.assertNotEqual(marked_report((7, 8), P), marked_report((8, 7), P))
        self.assertNotEqual(marked_report((8, 8, 9), P),
                            marked_report((8, 9, 8), P))
        # Reordering that only renames unlabelled classes' first
        # occurrences is still a different word/report pair, consistently:
        self.assertEqual(marked_report((9, 8, 9), P),
                         (('U', 0), ('U', 1), ('U', 0)))

    def test_changed_P_invalidates(self):
        x = (7, 8)
        self.assertNotEqual(marked_report(x, {7}), marked_report(x, {8}))
        self.assertNotEqual(marked_report(x, {7}), marked_report(x, {7, 8}))
        # A report computed for one P must not be read under another:
        # (('P',7),('U',0)) under P={8} is not the marked report of x.
        self.assertNotEqual(marked_report(x, {7}), marked_report(x, {8}))


class TestAppend(unittest.TestCase):
    def test_append_probe_determined_and_correct(self):
        for P in subsets(A3):
            for x in INPUTS:
                r = marked_report(x, P)
                for p in P:
                    self.assertEqual(marked_append(r, P, p),
                                     marked_report(x + (p,), P))

    def test_append_unprobed_domain(self):
        for P in subsets(A3):
            for x in INPUTS:
                r = marked_report(x, P)
                for a in A3 - P:
                    if all(e[0] == 'P' for e in r):
                        self.assertEqual(marked_append(r, P, a),
                                         marked_report(x + (a,), P))
                    else:
                        with self.assertRaises(UndeterminedAppend):
                            marked_append(r, P, a)

    def test_append_unprobed_genuinely_undetermined(self):
        # Smallest witness: P={7}, report of (8,) equals report of (9,);
        # appending 8 gives different marked reports.
        P = {7}
        self.assertEqual(marked_report((8,), P), marked_report((9,), P))
        self.assertNotEqual(marked_report((8, 8), P), marked_report((9, 8), P))

    def test_append_sole_unprobed_with_alphabet_term(self):
        # Given known A with exactly one unprobed literal, appending it
        # is determined even when an unlabelled class is present; the
        # alphabet is an extra term beyond (report, P, a).
        for P in subsets(A3):
            if len(A3 - P) != 1:
                continue
            a = next(iter(A3 - P))
            for x in INPUTS:
                r = marked_report(x, P)
                self.assertEqual(marked_append(r, P, a, A=A3),
                                 marked_report(x + (a,), P))
                if any(e[0] == 'U' for e in r):
                    with self.assertRaises(UndeterminedAppend):
                        marked_append(r, P, a)  # without the A term
        # Unrealized report over such A is refused, not extended.
        with self.assertRaises(UndeterminedAppend):
            marked_append((('U', 0), ('U', 1)), {7, 8}, 9, A=A3)

    def test_append_fresh_with_certificate(self):
        for P in subsets(A3):
            for x in INPUTS:
                r = marked_report(x, P)
                fresh = [a for a in (10, 11) if a not in x and a not in P]
                a = fresh[0]
                self.assertEqual(marked_append_fresh_unprobed(r),
                                 marked_report(x + (a,), P))


class TestProfiles(unittest.TestCase):
    def test_repeated_probes_same_fibres(self):
        for P in subsets(A3):
            base = fibres(INPUTS, lambda x: singleton_profile(x, P))
            repeated = fibres(INPUTS, lambda x: singleton_profile(
                x, P, probes=sorted(P) * 2 + sorted(P)[:1]))
            self.assertEqual(base, repeated)

    def test_missing_probe_is_smaller_probe_set(self):
        # Omitting a probe from the profile = profile for P minus it,
        # strictly coarser in general.
        P = frozenset({7, 8})
        full = fibres(INPUTS, lambda x: singleton_profile(x, P))
        missing = fibres(INPUTS, lambda x: singleton_profile(x, P, probes=[7]))
        self.assertEqual(missing, fibres(
            INPUTS, lambda x: singleton_profile(x, frozenset({7}))))
        self.assertNotEqual(full, missing)
        self.assertLess(len(missing), len(full))

    def test_fibre_equality_all_subsets(self):
        # Marked = singleton = suffix(<=3), actual partitions, both
        # numbering conventions.  Reference suffix partition is built
        # only from K(x++z); outputs longer than 4 occur (z up to 3).
        for P in subsets(A3):
            marked = fibres(INPUTS, lambda x: marked_report(x, P))
            for pres in ('relation', 'first', 'last'):
                self.assertEqual(
                    marked,
                    fibres(INPUTS, lambda x: singleton_profile(x, P, presentation=pres)),
                    f"P={sorted(P)} singleton/{pres}")
                self.assertEqual(
                    marked,
                    fibres(INPUTS, lambda x: suffix_profile(x, P, 3, presentation=pres)),
                    f"P={sorted(P)} suffix/{pres}")


class TestThreshold(unittest.TestCase):
    def test_decode_when_at_most_one_unprobed(self):
        for P in subsets(A3):
            if len(A3 - P) <= 1:
                for x in INPUTS:
                    self.assertEqual(decode_marked(marked_report(x, P), P, A3), x)
            else:
                self.assertIsNone(decode_marked(marked_report((7,), P), P, A3))

    def test_fresh_unprobed_failure(self):
        # Two distinct unprobed literals: same marked report, different words.
        for P in subsets(A3):
            unprobed = sorted(A3 - P)
            if len(unprobed) >= 2:
                c, d = unprobed[:2]
                self.assertEqual(marked_report((c,), P), marked_report((d,), P))
                self.assertNotEqual((c,), (d,))


if __name__ == '__main__':
    unittest.main()
