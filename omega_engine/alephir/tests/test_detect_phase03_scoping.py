"""Phase 03 regressions: de Bruijn scoping, alias expansion and loose-variable
dependence in detection (Python mirror of the Rust `phase03_domain_tests`).

AuthorityEffect: None.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from aleph_ir.domain import detect_alias_subterms as DALIAS
from aleph_ir.domain import detect_pairs as DPAIR
from aleph_ir.domain import detect_records as DREC

C = DREC.const
X = C("X")
F = C("F")
NAT = C("Nat")


def dfn(name, body, file):
    return DREC.record(file, name, "def", 0, ["pi", 0, X, X], body)


def _subtrees(tree):
    out = []

    def walk(node):
        if not isinstance(node, list) or not node:
            return
        tag = node[0]
        if tag in ("@", "lam", "pi", "let", "proj", "v"):
            out.append(node)
        positions = {"@": (1, 2), "lam": (2, 3), "pi": (2, 3),
                     "let": (2, 3, 4), "proj": (3,)}.get(tag, ())
        if tag == "v":
            return
        for i in positions:
            walk(node[i])

    walk(tree)
    return out


class TestOwnRootNormalization(unittest.TestCase):
    def test_lam_inner_app_is_loose_at_its_own_root(self):
        tree = ["lam", 0, X, ["@", F, ["v", 0]]]
        out = []
        whole, size = DALIAS._normalized_subterms_fast(tree, 0, out)
        self.assertEqual(whole, tree)
        self.assertEqual(size, 5)
        norms = [n for n, _ in out]
        self.assertIn(["@", F, ["v_free", 0]], norms)
        self.assertIn(["v_free", 0], norms)
        self.assertNotIn(["@", F, ["v", 0]], norms)

    def test_every_emitted_norm_matches_reference_normalizer(self):
        tree = ["lam", 0, X, ["pi", 0, ["@", F, ["v", 0]],
                              ["let", 0, X, ["v", 1], ["@", ["v", 0], ["v", 2]]]]]
        out = []
        DALIAS._normalized_subterms_fast(tree, 0, out)
        expected = sorted(repr(DALIAS._normalize(t, 0)) for t in _subtrees(tree))
        got = sorted(repr(n) for n, _ in out if isinstance(n, list) and n
                     and n[0] in ("@", "lam", "pi", "let", "proj", "v", "v_free"))
        self.assertEqual(got, expected)

    def test_nonzero_root_depth_is_refused(self):
        with self.assertRaises(ValueError):
            DALIAS._normalized_subterms_fast(["v", 0], 1, [])


class TestAliasExpansionScope(unittest.TestCase):
    def test_metadata_positions_are_not_walked(self):
        wl = DALIAS.AliasWhitelist({"A.alias": ["c", DREC.name_tree("A.real"), []]})
        for tree in (["sort", ["c", DREC.name_tree("A.alias"), []]],
                     ["lam", ["c", DREC.name_tree("A.alias"), []], X, ["v", 0]]):
            out = DALIAS.expand_aliases(tree, wl)
            self.assertEqual(out.expanded, tree)
            self.assertEqual(out.count, 0)

    def test_tree_target_keeps_occurrence_levels(self):
        lv = [["param", "u"]]
        occ = ["c", DREC.name_tree("A.alias"), lv]
        wl = DALIAS.AliasWhitelist({"A.alias": ["@", ["c", DREC.name_tree("A.real"), []], C("K")]})
        out = DALIAS.expand_aliases(occ, wl)
        self.assertEqual(out.expanded, ["@", ["c", DREC.name_tree("A.real"), lv], C("K")])

    def test_conflicting_or_lost_levels_fail_closed(self):
        lv = [["param", "u"]]
        occ = ["c", DREC.name_tree("A.alias"), lv]
        wl = DALIAS.AliasWhitelist({"A.alias": ["c", DREC.name_tree("A.real"), [["zero"]]]})
        with self.assertRaisesRegex(ValueError, "alias-level-conflict"):
            DALIAS.expand_aliases(occ, wl)
        wl = DALIAS.AliasWhitelist({"A.alias": ["lam", 0, X, ["v", 0]]})
        with self.assertRaisesRegex(ValueError, "alias-level-loss"):
            DALIAS.expand_aliases(occ, wl)


class TestAliasIndexedBucketing(unittest.TestCase):
    def test_alias_expansion_drives_indexed_retrieval(self):
        recs = [
            dfn("Aleph.f", ["lam", 0, X, DREC.app(C("A.alias"), C("K"), ["v", 0])], "out/Aleph/F.lean"),
            dfn("Math.g", ["lam", 0, X, DREC.app(C("A.real"), C("K"), ["v", 0])], "out/Math/G.lean"),
            dfn("Math.a", ["lam", 0, X, DREC.app(C("B.other"), C("J"), ["v", 0])], "out/Math/A.lean"),
        ]
        wl = DALIAS.AliasWhitelist({"A.alias": "A.real"})
        res = DPAIR.bucket_pairs(recs, mode="cross", aliases=wl, max_pairs_per_bucket=1)
        self.assertEqual(len(res["pairs"]), 1)
        pair = res["pairs"][0]
        self.assertEqual((pair.left.name, pair.right.name), ("Aleph.f", "Math.g"))
        self.assertTrue(pair.same_body_after_alias)
        self.assertTrue(pair.shared_rare_subterms)


class TestLooseVariableDependence(unittest.TestCase):
    def test_closed_nested_binder_is_not_dependence(self):
        eq = lambda a, b: DREC.app(C("Eq"), NAT, a, b)  # noqa: E731
        self.assertFalse(DREC.contains_var(["pi", 0, NAT, eq(["v", 0], ["v", 0])]))
        self.assertTrue(DREC.contains_var(["pi", 0, NAT, eq(["v", 0], ["v", 1])]))
        self.assertTrue(DREC.contains_var(["v", 0]))
        self.assertFalse(DREC.contains_var(["let", 0, NAT, C("Nat.zero"), ["v", 0]]))
        self.assertTrue(DREC.contains_var(["let", 0, NAT, ["v", 0], ["v", 0]]))


if __name__ == "__main__":
    unittest.main()
