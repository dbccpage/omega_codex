"""Slice 3 tests: candidate detection + law patterns (synthetic IR)."""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from aleph_ir.domain import detect_alias_subterms as DALIAS
from aleph_ir.domain import detect_laws as DLAW
from aleph_ir.domain import detect_pairs as DPAIR
from aleph_ir.domain import detect_records as DREC
from aleph_ir.infrastructure import corpus_files as CF

C = DREC.const
V = lambda i: ["v", i]  # noqa: E731
APP = DREC.app
PI = lambda dom, body, kind=0: ["pi", kind, dom, body]  # noqa: E731
EQ = lambda a, b, ty=None: APP(C("Eq"), ty or C("X"), a, b)  # noqa: E731
IFF = lambda a, b: APP(C("Iff"), a, b)  # noqa: E731
AND = lambda a, b: APP(C("And"), a, b)  # noqa: E731
X = C("X")


def _pilot_evidence(name: str) -> Path:
    root = Path(os.environ["ALEPH_PILOT_DIR"]) if os.environ.get("ALEPH_PILOT_DIR") else (
        Path(__file__).resolve().parent.parent / "pilot" / "evidence")
    return root / name


def thm(name, ty, universe=0, file="out/Aleph/F.lean"):
    return DREC.record(file, name, "theorem", universe, ty, None)


def dfn(name, ty, body, group=None, file="out/Aleph/F.lean", universe=0):
    return DREC.record(file, name, "def", universe, ty, body, group=group)


def laws_of(records):
    return DLAW.detect_laws(records)


def only(records, law):
    return [h for h in laws_of(records) if h.law == law]


# --- reusable theorem shapes (de Bruijn: last binder = 0) ------------------
def classifier_thm(name="A.N_classifies", op="A.N", rel="A.E"):
    # forall x y, N x = N y <-> E x y
    return thm(name, PI(X, PI(X, IFF(EQ(APP(C(op), V(1)), APP(C(op), V(0))),
                                     APP(C(rel), V(1), V(0))))))


def step_thm(name="A.E_N", op="A.N", rel="A.E"):
    # forall x, E x (N x)
    return thm(name, PI(X, APP(C(rel), V(0), APP(C(op), V(0)))))


def decoder_thm(name="A.decode_N", op="A.N", dec="A.d"):
    # forall x, d (N x) = x
    return thm(name, PI(X, EQ(APP(C(dec), APP(C(op), V(0))), V(0))))


class TestLawShapes(unittest.TestCase):
    def test_classification(self):
        hits = only([classifier_thm()], "classification")
        self.assertEqual(len(hits), 1)
        h = hits[0]
        self.assertEqual(h.operation, "A.N")
        self.assertEqual(h.relation, "A.E")
        self.assertEqual(h.direction, "iff_eq_left")
        self.assertEqual(h.parameter_substitution, {"x": 1, "y": 0})
        self.assertEqual(h.confidence, "syntactic-lead")
        self.assertEqual(h.pilot_role, "classifier")
        self.assertEqual(len(h.hypotheses), 2)
        self.assertEqual(h.universe_count, 0)

    def test_classification_reversed_iff_and_relation_recorded(self):
        t = thm("A.t", PI(X, PI(X, IFF(APP(C("A.E"), V(1), V(0)),
                                       EQ(APP(C("A.N"), V(1)),
                                          APP(C("A.N"), V(0)))))))
        hits = only([t], "classification")
        self.assertEqual(hits[0].direction, "iff_eq_right")

    def test_one_direction_classifier_is_near_miss(self):
        # forall x y, N x = N y -> E x y   (hypothesis binder, then E 2 1)
        fwd = thm("A.fwd", PI(X, PI(X, PI(
            EQ(APP(C("A.N"), V(1)), APP(C("A.N"), V(0))),
            APP(C("A.E"), V(2), V(1))))))
        # forall x y, E x y -> N x = N y
        rev = thm("A.rev", PI(X, PI(X, PI(
            APP(C("A.E"), V(1), V(0)),
            EQ(APP(C("A.N"), V(2)), APP(C("A.N"), V(1)))))))
        self.assertEqual(only([fwd, rev], "classification"), [])

    def test_classifier_same_var_is_near_miss(self):
        t = thm("A.t", PI(X, IFF(EQ(APP(C("A.N"), V(0)), APP(C("A.N"), V(0))),
                                 APP(C("A.E"), V(0), V(0)))))
        self.assertEqual(only([t], "classification"), [])

    def test_idempotence_strict(self):
        t = thm("A.members_members",
                PI(X, EQ(APP(C("A.members"), APP(C("A.members"), V(0))),
                         APP(C("A.members"), V(0)))))
        hits = laws_of([t])
        self.assertEqual([h.law for h in hits], ["idempotence"])
        self.assertEqual(hits[0].operation, "A.members")

    def test_readout_not_idempotence_normalized_rows(self):
        # labels (normalizedRows rows) = labels rows, named *_idempotent:
        # readout preservation only, operation labels, subject normalizedRows.
        t = thm("A.normalizedRows_idempotent",
                PI(X, EQ(APP(C("A.labels"), APP(C("A.normalizedRows"), V(0))),
                         APP(C("A.labels"), V(0)))))
        hits = laws_of([t])
        self.assertEqual([h.law for h in hits], ["readout_preservation"])
        h = hits[0]
        self.assertEqual(h.operation, "A.labels")
        self.assertEqual(h.subject_operation, "A.normalizedRows")
        self.assertEqual(h.readout, "A.labels")
        self.assertEqual(h.pilot_role, "readout_invariance")

    def test_reconstruction_identity_and_readout_forms(self):
        ident = decoder_thm()
        hits = only([ident], "reconstruction")
        self.assertEqual(len(hits), 1)
        self.assertEqual((hits[0].operation, hits[0].decoder), ("A.N", "A.d"))
        self.assertEqual(hits[0].extra["recovered"], "identity")
        # d (N x) = q x
        qform = thm("A.q", PI(X, EQ(APP(C("A.d"), APP(C("A.N"), V(0))),
                                    APP(C("A.q"), V(0)))))
        hits = laws_of([qform])
        self.assertEqual([h.law for h in hits], ["reconstruction"])
        self.assertEqual(hits[0].readout, "A.q")
        # reversed orientation x = d (N x)
        rev = thm("A.r", PI(X, EQ(V(0), APP(C("A.d"), APP(C("A.N"), V(0))))))
        self.assertEqual(only([rev], "reconstruction")[0].direction,
                         "eq_reverse")

    def test_binary_transport(self):
        # forall x y, m (N x) (N y) = N (star x y)
        t = thm("A.combine", PI(X, PI(X, EQ(
            APP(C("A.m"), APP(C("A.N"), V(1)), APP(C("A.N"), V(0))),
            APP(C("A.N"), APP(C("A.star"), V(1), V(0)))))))
        hits = laws_of([t])
        self.assertEqual([h.law for h in hits], ["binary_transport"])
        self.assertEqual(hits[0].operation, "A.N")
        self.assertEqual(hits[0].combiner, "A.m")
        self.assertEqual(hits[0].parameter_substitution, {"x": 1, "y": 0})

    def test_transformation_descent(self):
        # forall x y, N x = N y -> N (T x) = N (T y)
        # hyp domain frame: y=0,x=1; conclusion frame: hyp=0,y=1,x=2
        t = thm("A.descent", PI(X, PI(X, PI(
            EQ(APP(C("A.N"), V(1)), APP(C("A.N"), V(0))),
            EQ(APP(C("A.N"), APP(C("A.T"), V(2))),
               APP(C("A.N"), APP(C("A.T"), V(1))))))))
        hits = laws_of([t])
        self.assertEqual([h.law for h in hits], ["transformation_descent"])
        h = hits[0]
        self.assertEqual((h.operation, h.transformation), ("A.N", "A.T"))
        self.assertEqual(h.parameter_substitution, {"x": 2, "y": 1})
        # hypothesis binder is a visible domain restriction
        self.assertTrue(any(r["position"] == 2
                            for r in h.domain_restrictions))

    def test_descent_near_misses(self):
        # different transformations T vs U
        diff_t = thm("A.bad", PI(X, PI(X, PI(
            EQ(APP(C("A.N"), V(1)), APP(C("A.N"), V(0))),
            EQ(APP(C("A.N"), APP(C("A.T"), V(2))),
               APP(C("A.N"), APP(C("A.U"), V(1))))))))
        # different report M in conclusion
        diff_n = thm("A.bad2", PI(X, PI(X, PI(
            EQ(APP(C("A.N"), V(1)), APP(C("A.N"), V(0))),
            EQ(APP(C("A.M"), APP(C("A.T"), V(2))),
               APP(C("A.M"), APP(C("A.T"), V(1))))))))
        self.assertEqual(only([diff_t, diff_n], "transformation_descent"), [])

    def test_certificate_validation(self):
        # forall p, check p = true <-> (headerOk p /\ bodyOk p)
        t = thm("A.cert", PI(C("Packet"), IFF(
            EQ(APP(C("A.check"), V(0)), C("Bool.true"), ty=C("Bool")),
            AND(APP(C("A.headerOk"), V(0)), APP(C("A.bodyOk"), V(0))))))
        hits = laws_of([t])
        self.assertEqual([h.law for h in hits], ["certificate_validation"])
        h = hits[0]
        self.assertEqual(h.operation, "A.check")
        self.assertEqual(h.condition_heads, ["A.headerOk", "A.bodyOk"])
        self.assertEqual(h.direction, "iff_accept_left")

    def test_certificate_near_misses(self):
        # one direction only: check p = true -> conditions
        one_dir = thm("A.one", PI(C("Packet"), PI(
            EQ(APP(C("A.check"), V(0)), C("Bool.true"), ty=C("Bool")),
            APP(C("A.headerOk"), V(1)))))
        # acceptance against false
        false_eq = thm("A.false", PI(C("Packet"), IFF(
            EQ(APP(C("A.check"), V(0)), C("Bool.false"), ty=C("Bool")),
            APP(C("A.headerOk"), V(0)))))
        # classifier shape is not a certificate
        self.assertEqual(only([one_dir, false_eq], "certificate_validation"),
                         [])
        self.assertEqual(only([classifier_thm()], "certificate_validation"),
                         [])

    def test_hypotheses_and_universes_recorded(self):
        # forall (h : P x) ... with a universe parameter count of 2
        t = thm("A.hyp", PI(X, PI(APP(C("A.P"), V(0)),
                                  EQ(APP(C("A.c"), APP(C("A.c"), V(1))),
                                     APP(C("A.c"), V(1))))), universe=2)
        h = only([t], "idempotence")[0]
        self.assertEqual(h.universe_count, 2)
        self.assertEqual(len(h.hypotheses), 2)
        self.assertTrue(h.domain_restrictions)


class TestRepresentativeAndJoins(unittest.TestCase):
    def test_representative_joined(self):
        hits = laws_of([classifier_thm(), step_thm()])
        rep = [h for h in hits if h.law == "representative"]
        self.assertEqual(len(rep), 1)
        self.assertEqual(rep[0].operation, "A.N")
        self.assertEqual(rep[0].relation, "A.E")
        self.assertEqual(rep[0].evidence, ["A.N_classifies", "A.E_N"])
        self.assertEqual(rep[0].direction, "joined_classifier_step")

    def test_representative_halves_alone_do_not_suffice(self):
        self.assertEqual(only([classifier_thm()], "representative"), [])
        self.assertEqual(only([step_thm()], "representative"), [])

    def test_representative_and_form_single_theorem(self):
        t = thm("A.both", PI(X, PI(X, AND(
            IFF(EQ(APP(C("A.c"), V(1)), APP(C("A.c"), V(0))),
                APP(C("A.E"), V(1), V(0))),
            # step in this frame: E y (c y) with y=0
            APP(C("A.E"), V(0), APP(C("A.c"), V(0)))))))
        rep = only([t], "representative")
        self.assertEqual(len(rep), 1)
        self.assertEqual(rep[0].evidence, ["A.both"])

    def test_representative_relation_mismatch_refused(self):
        # classifier w.r.t. E, step w.r.t. F: must not combine
        hits = laws_of([classifier_thm(rel="A.E"), step_thm(rel="A.F")])
        self.assertEqual([h for h in hits if h.law == "representative"], [])

    def test_classifier_decoder_different_operations_never_combine(self):
        clf = only([classifier_thm(op="A.N")], "classification")[0]
        dec = only([decoder_thm(op="A.M")], "reconstruction")[0]
        self.assertFalse(DLAW.can_join(clf, dec))
        with self.assertRaises(DREC.IncompatibleJoin):
            DLAW.combine_hits(clf, dec)
        profiles = DLAW.joined_profiles([clf, dec])
        self.assertEqual(len(profiles), 2)
        self.assertEqual({p["operation"] for p in profiles}, {"A.N", "A.M"})

    def test_classifier_decoder_same_operation_combines(self):
        clf = only([classifier_thm(op="A.N")], "classification")[0]
        dec = only([decoder_thm(op="A.N")], "reconstruction")[0]
        self.assertTrue(DLAW.can_join(clf, dec))
        profile = DLAW.combine_hits(clf, dec)
        self.assertEqual(profile["laws"], ["classification", "reconstruction"])
        self.assertEqual(len(DLAW.joined_profiles([clf, dec])), 1)

    def test_parameter_substitution_mismatch_refused(self):
        # classifier for N p, decoder for N q (different parameter vars):
        # forall p x y, N p x = N p y <-> E x y   (p=2,x=1,y=0)
        clf_t = thm("A.clf_p", PI(X, PI(X, PI(X, IFF(
            EQ(APP(C("A.N"), V(2), V(1)), APP(C("A.N"), V(2), V(0))),
            APP(C("A.E"), V(1), V(0)))))))
        # forall q x, d (N q x) = x is not our shape; use d (N p x) with
        # p at a different telescope position: forall x p, d (N p x) = x
        # (x=1, p=0): signature N (v 0) vs classifier N (v 2).
        dec_t = thm("A.dec_p", PI(X, PI(X, EQ(
            APP(C("A.d"), APP(C("A.N"), V(0), V(1))), V(1)))))
        clf = only([clf_t], "classification")[0]
        dec = only([dec_t], "reconstruction")[0]
        self.assertEqual(clf.subject_operation, dec.subject_operation)
        self.assertFalse(DLAW.can_join(clf, dec))
        with self.assertRaises(DREC.IncompatibleJoin):
            DLAW.combine_hits(clf, dec)


class TestBucketing(unittest.TestCase):
    TY = PI(X, X)
    BODY = ["lam", 0, X, V(0)]

    def test_cross_and_within_modes(self):
        recs = [
            dfn("Aleph.f", self.TY, self.BODY, file="out/Aleph/F.lean"),
            dfn("Math.g", self.TY, self.BODY, file="out/Math/G.lean"),
            dfn("Aleph.h", self.TY, ["lam", 0, X, APP(C("A.k"), V(0))],
                file="out/Aleph/F.lean"),
        ]
        cross = DPAIR.bucket_pairs(recs, mode="cross")
        self.assertEqual({(p.left.name, p.right.name) for p in cross["pairs"]},
                         {("Aleph.f", "Math.g"), ("Aleph.h", "Math.g")})
        within = DPAIR.bucket_pairs(recs, mode="within")
        self.assertEqual({(p.left.name, p.right.name)
                          for p in within["pairs"]},
                         {("Aleph.f", "Aleph.h")})
        # same-body pair ranks first
        self.assertTrue(cross["pairs"][0].same_body)
        self.assertFalse(cross["incomplete"])

    def test_hash_collision_never_merges(self):
        recs = [
            dfn("A.f", PI(X, X), self.BODY, group="g1"),
            dfn("B.g", PI(X, C("Y")), self.BODY, group="g2"),
            dfn("B.h", PI(X, X), self.BODY, group="g2"),
        ]
        # Constant hash: every record lands in one hash bucket; full-key
        # partition must still separate the different type.
        result = DPAIR.bucket_pairs(recs, mode="cross",
                                hash_fn=lambda k: "collision")
        self.assertEqual({(p.left.name, p.right.name)
                          for p in result["pairs"]}, {("A.f", "B.h")})
        groups = DPAIR.exact_matches(recs, hash_fn=lambda k: "collision")
        self.assertEqual(len(groups), 1)
        self.assertEqual([r.name for r in groups[0]["records"]],
                         ["A.f", "B.h"])

    def test_ranking_same_body_then_rare_then_name(self):
        rare_body = ["lam", 0, X, APP(C("A.rare"), C("A.a"), V(0))]
        recs = [
            dfn("Aleph.alpha", self.TY, rare_body, file="out/Aleph/F.lean"),
            dfn("Math.alpha", self.TY, rare_body, file="out/Math/G.lean"),
            dfn("Math.beta", self.TY,
                ["lam", 0, X, APP(C("A.rare"), C("A.a"), APP(C("A.z"), V(0)))],
                file="out/Math/G.lean"),
            dfn("Math.gamma", self.TY, ["lam", 0, X, V(0)],
                file="out/Math/G.lean"),
        ]
        pairs = DPAIR.bucket_pairs(recs, mode="cross")["pairs"]
        self.assertEqual(pairs[0].right.name, "Math.alpha")  # same body
        self.assertTrue(pairs[0].same_body)
        self.assertEqual(pairs[1].right.name, "Math.beta")   # shared rare
        self.assertTrue(pairs[1].shared_rare_subterms)
        self.assertEqual(pairs[2].right.name, "Math.gamma")

    def test_hot_bucket_cutoff_recorded(self):
        recs = [dfn(f"Aleph.f{i}", self.TY, ["lam", 0, X, APP(C(f"A.k{i}"), V(0))],
                    file="out/Aleph/F.lean") for i in range(4)]
        recs += [dfn(f"Math.g{i}", self.TY, ["lam", 0, X, APP(C(f"B.k{i}"), V(0))],
                     file="out/Math/G.lean") for i in range(4)]
        result = DPAIR.bucket_pairs(recs, mode="cross", max_pairs_per_bucket=3)
        self.assertTrue(result["incomplete"])
        self.assertEqual(result["total_pairs"], 16)
        self.assertEqual(result["emitted_pairs"], 3)
        self.assertEqual(result["omitted_pairs"], 13)
        self.assertEqual(len(result["buckets"]), 1)
        stats = result["buckets"][0]
        self.assertTrue(stats.incomplete)
        self.assertEqual((stats.total_pairs, stats.emitted_pairs,
                          stats.omitted_pairs), (16, 3, 13))
        # deterministic: same input, same emitted prefix
        again = DPAIR.bucket_pairs(recs, mode="cross", max_pairs_per_bucket=3)
        self.assertEqual([(p.left.name, p.right.name) for p in result["pairs"]],
                         [(p.left.name, p.right.name) for p in again["pairs"]])

    def test_match_helpers_and_theorems_excluded(self):
        recs = [
            dfn("A.f.match_1", self.TY, self.BODY, group="g1"),
            dfn("B.g", self.TY, self.BODY, group="g2"),
            thm("B.t", self.TY),
        ]
        self.assertEqual(DPAIR.bucket_pairs(recs, mode="all")["pairs"], [])

    def test_pilot_row_input(self):
        rows = [["out/Aleph/F.lean", "A.f", "def", 0, self.TY, self.BODY],
                ["out/Math/G.lean", "B.g", "def", 0, self.TY, self.BODY]]
        recs = DREC.load_records([json.dumps(r) for r in rows])
        result = DPAIR.bucket_pairs(recs, mode="cross")
        self.assertEqual(len(result["pairs"]), 1)
        self.assertTrue(result["pairs"][0].same_body)


class TestAliasExpansion(unittest.TestCase):
    def test_one_level_no_chaining_original_retained(self):
        wl = DALIAS.AliasWhitelist({"A.alias": "A.mid", "A.mid": "A.final"})
        tree = APP(C("A.alias"), V(0))
        out = DALIAS.expand_aliases(tree, wl)
        self.assertEqual(DREC.head_name(out.expanded), "A.mid")  # not A.final
        self.assertEqual(out.original, tree)
        self.assertEqual(tree, APP(C("A.alias"), V(0)))  # unmutated
        self.assertEqual(out.count, 1)
        self.assertFalse(out.truncated)

    def test_bounded_count_truncates(self):
        wl = DALIAS.AliasWhitelist({"A.alias": "A.real"}, max_expansions=2)
        tree = APP(C("A.f"), APP(C("A.alias"), V(0)),
                   APP(C("A.alias"), APP(C("A.alias"), V(0))))
        out = DALIAS.expand_aliases(tree, wl)
        self.assertEqual(out.count, 2)
        self.assertTrue(out.truncated)

    def test_whitelist_file_formats(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "aliases.json"
            p.write_text(json.dumps(
                {"aliases": {"A.alias": "A.real"}, "max_expansions": 5}))
            wl = CF.load_alias_whitelist(p)
            self.assertEqual(wl.mapping, {"A.alias": "A.real"})
            self.assertEqual(wl.max_expansions, 5)
            p2 = Path(td) / "aliases.txt"
            p2.write_text("# comment\nA.alias -> A.real\nB.x\tB.y\n")
            wl2 = CF.load_alias_whitelist(p2)
            self.assertEqual(wl2.mapping, {"A.alias": "A.real", "B.x": "B.y"})

    def test_alias_bucket_matching(self):
        ty = PI(X, X)
        recs = [
            dfn("Aleph.f", ty, ["lam", 0, X, APP(C("A.alias"), V(0))],
                file="out/Aleph/F.lean"),
            dfn("Math.g", ty, ["lam", 0, X, APP(C("A.real"), V(0))],
                file="out/Math/G.lean"),
        ]
        plain = DPAIR.bucket_pairs(recs, mode="cross")["pairs"][0]
        self.assertFalse(plain.same_body)
        wl = DALIAS.AliasWhitelist({"A.alias": "A.real"})
        aliased = DPAIR.bucket_pairs(recs, mode="cross", aliases=wl)["pairs"][0]
        self.assertFalse(aliased.same_body)  # exact claim unchanged
        self.assertTrue(aliased.same_body_after_alias)
        self.assertEqual(aliased.alias_expansions, 1)


class TestSubtermMatching(unittest.TestCase):
    def test_rare_subterm_across_signatures(self):
        shared = APP(C("A.rareOp"), C("A.seed"), C("A.tag"))
        recs = [
            dfn("A.f", PI(X, X), ["lam", 0, X, APP(C("A.wrap"), shared, V(0))]),
            dfn("B.g", PI(C("Y"), C("Y")),
                ["lam", 0, C("Y"), APP(C("B.wrap"), shared, V(0))]),
            dfn("C.h", PI(X, C("Y")), ["lam", 0, X, V(0)]),
        ]
        result = DALIAS.subterm_candidate_pairs(recs, max_df=2)
        self.assertEqual(result["total_pairs"], 1)
        pair = result["pairs"][0]
        self.assertEqual({pair.left.name, pair.right.name}, {"A.f", "B.g"})
        self.assertFalse(pair.same_type)
        self.assertTrue(any(s["head"] == "A.rareOp"
                            for s in pair.shared))

    def test_common_subterm_not_rare_and_same_type_excluded(self):
        shared = APP(C("A.common"), C("A.seed"))
        recs = [dfn(f"A.f{i}", PI(X, X),
                    ["lam", 0, X, APP(C("A.wrap"), shared, V(0))])
                for i in range(6)]
        result = DALIAS.subterm_candidate_pairs(recs, max_df=4)
        self.assertEqual(result["total_pairs"], 0)  # df 6 > max, same type


class TestPilotReference(unittest.TestCase):
    """Supplied pilot reference (laws.tsv / results.tsv): expected shape.
    decl.jsonl is not in work/baseline/run/, so no replay comparison."""

    def test_supplied_laws_tsv_counts(self):
        path = _pilot_evidence("laws.tsv")
        if not path.exists():
            self.skipTest("supplied laws.tsv not present")
        rows = [line.split("\t") for line in
                path.read_text().splitlines()[1:] if line.strip()]
        from collections import Counter
        counts = Counter(r[0] for r in rows)
        self.assertEqual(len(rows), 42)
        self.assertEqual(counts, {"classifier": 18, "round_trip": 15,
                                  "readout_invariance": 7,
                                  "idempotence": 1, "binary_transport": 1})
        # every pilot role is a law this detector can emit
        self.assertTrue(set(counts) <= set(DREC.PILOT_ROLE.values()))

    def test_supplied_results_tsv_pairs(self):
        path = _pilot_evidence("results.tsv")
        if not path.exists():
            self.skipTest("supplied results.tsv not present")
        rows = [line for line in path.read_text().splitlines()[1:]
                if line.strip()]
        self.assertEqual(len(rows), 29)


if __name__ == "__main__":
    unittest.main()
