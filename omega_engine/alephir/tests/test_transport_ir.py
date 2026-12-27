"""Tests for aleph_ir.transport_ir.  AuthorityEffect: None.

Run from the package root (the directory holding ``aleph_ir/``):
``python3 -m unittest tests.test_transport_ir -v``.  Requires the
existing ``aleph_ir/component_boundary.py`` beside ``transport_ir.py``;
this slice deliberately does not duplicate it.

Semantics under test: shape-complete is never "verified"; replay/cost
claims are caller-asserted/declared; claimed obstructions are distinct
from finite-checked ones; one typed canonical equality everywhere;
records are immutable snapshots.
"""
from __future__ import annotations

import enum
import itertools
import sys
import unittest
from collections import namedtuple
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir.domain.component_boundary import Component, witness_paths  # noqa: E402
from aleph_ir.domain.transport_canonical import MAX_CANONICAL_INT_BITS, MISSING, RefusalError, canonical_equal, canonical_json, canonicalize
from aleph_ir.domain.transport_record import CheckedObstructionRecord, ObstructionRecord, TransportRecord, make_obstruction
from aleph_ir.domain.transport_cost import CostAccount, CostVector, cost_account, declared_cost_vector, declared_collection_ratio, declared_ratio_exact
from aleph_ir.domain.transport_finite import Decoder, FactorsResult, factors_finite, joint_pattern, kernel_pattern, make_checked_obstruction, meet_partitions, partition_refines, route_failed_transport
from aleph_ir.domain.transport_identity import DeclIdentity, LawFingerprint, StructuralLawSignature, display_collision, find_display_collisions, identity_from_display, law_candidate_match

P = Component.plain
Q = Component.quoted_text


def ident(module, name, exact_key="exact-1"):
    return DeclIdentity(module=tuple(module), name=tuple(name),
                        exact_key=exact_key)


def complete_transport(**overrides):
    fields = dict(
        src=ident([P("Aleph")], [P("Foo")], "src-key"),
        dst=ident([P("Aleph")], [P("Bar")], "dst-key"),
        relation="transport",
        direction="forward",
        adapter_tree=["app", ["const", "Aleph.adapt"], ["bvar", 0]],
        context=(("x", ["const", "Nat"]),),
        obligations=("obligation-1",),
        discharged=("obligation-1",),
        residuals=(),
        environment_kind="full-environment-manifest",
        toolchain="4.35.0",
        replay_claimed=True,
        axioms=("propext", "Quot.sound"),
        adapter_cost=3,
        residual_cost=2,
        certificate_cost=5,
    )
    fields.update(overrides)
    return TransportRecord(**fields)


class DeclIdentityTests(unittest.TestCase):
    def test_display_collision_abc_vs_a_quoted_bc(self):
        left = ident([], [P("A"), P("B"), P("C")])
        right = ident([], [P("A"), Q("B.C")])
        self.assertEqual(left.flatten(), "A.B.C")
        self.assertEqual(left.flatten(), right.flatten())
        self.assertNotEqual(left.identity_key(), right.identity_key())
        self.assertNotEqual(left, right)
        self.assertTrue(display_collision(left, right))

    def test_repair_datum_separates_classic_collision(self):
        left = ident([], [P("A"), P("B"), P("C")])
        right = ident([], [P("A"), Q("B.C")])
        self.assertEqual(left.repair_datum(), ("A.B", 3, ("C", False)))
        self.assertEqual(right.repair_datum(), ("A", 2, ("B.C", True)))
        self.assertNotEqual(left.repair_datum(), right.repair_datum())

    def test_exact_key_is_part_of_identity(self):
        left = ident([P("M")], [P("f")], "key-1")
        right = ident([P("M")], [P("f")], "key-2")
        unrecorded = ident([P("M")], [P("f")], None)
        self.assertTrue(display_collision(left, right))
        self.assertNotEqual(left.identity_key(), unrecorded.identity_key())
        self.assertFalse(left.stable_with(right))

    def test_module_name_split_is_identity(self):
        left = ident([P("A"), P("B")], [P("C")])
        right = ident([P("A")], [P("B"), P("C")])
        self.assertEqual(left.flatten(), right.flatten())
        self.assertNotEqual(left.identity_key(), right.identity_key())
        self.assertNotEqual(left.identity_digest(), right.identity_digest())

    def test_identity_from_display_refused(self):
        with self.assertRaises(RefusalError) as caught:
            identity_from_display("A.B.C")
        self.assertEqual(caught.exception.code,
                         "display-only-identity-refused")

    def test_find_display_collisions_over_witness_paths(self):
        identities = [DeclIdentity(module=(), name=path, exact_key="k")
                      for path in witness_paths() if path]
        pairs = find_display_collisions(identities)
        self.assertEqual(len(pairs), 1)
        self.assertEqual(pairs[0][0].flatten(), "A.B.C")

    def test_invalid_identity_refused(self):
        with self.assertRaises(RefusalError):
            DeclIdentity(module=(), name=(), exact_key="k")
        with self.assertRaises(RefusalError):
            DeclIdentity(module=("A",), name=(P("f"),), exact_key="k")
        with self.assertRaises(RefusalError):
            DeclIdentity(module=(), name=(Component("f", 1),), exact_key="k")
        with self.assertRaises(RefusalError) as caught:
            DeclIdentity(module=(), name=(P("\ud800"),), exact_key="k")
        self.assertEqual(caught.exception.code, "invalid-unicode")


class CanonicalEncodingTests(unittest.TestCase):
    def test_typed_encoding_distinguishes_types(self):
        distinct_pairs = [
            (Fraction(3, 4), ["fraction", 3, 4]),
            (True, 1),
            (False, 0),
            (Fraction(1, 1), 1),
            (1, "1"),
            ((1, 2), [1, 2]),
            (None, "none"),
            (None, ["none", None]),
            (["bool", True], True),
            ({"a": 1}, [["a", 1]]),
            ((("missing",)), ["missing"]),
        ]
        for left, right in distinct_pairs:
            self.assertNotEqual(canonical_json(left), canonical_json(right),
                                (left, right))
            self.assertFalse(canonical_equal(left, right), (left, right))

    def test_nested_tagged_lookalikes_distinct(self):
        self.assertNotEqual(
            canonical_json([Fraction(3, 4)]),
            canonical_json([["fraction", 3, 4]]))
        self.assertNotEqual(
            canonical_json({"x": Fraction(1, 2)}),
            canonical_json({"x": ["fraction", 1, 2]}))

    def test_dict_ordering_and_determinism(self):
        left = {"b": (1, 2), "a": Fraction(3, 4)}
        right = {"a": Fraction(6, 8), "b": (1, 2)}
        self.assertEqual(canonical_json(left), canonical_json(right))
        self.assertEqual(canonical_json(left), canonical_json(left))
        self.assertEqual(
            canonicalize(left),
            ["dict", [["a", ["fraction", 3, 4]],
                      ["b", ["tuple", [["int", 1], ["int", 2]]]]]])

    def test_tuple_list_not_identified(self):
        # No declared tuple/list equivalence in format v2.
        self.assertNotEqual(canonical_json((1,)), canonical_json([1]))

    def test_malformed_values_stable_refusals(self):
        cyclic = []
        cyclic.append(cyclic)
        cases = [
            (cyclic, "cyclic-value"),
            ("\ud800", "invalid-unicode"),
            ({"\ud800": 1}, "invalid-unicode"),
            (0.5, "float-refused"),
            ({1: "x"}, "non-string-key"),
            ({"x"}, "uncanonicalizable"),
            (b"bytes", "uncanonicalizable"),
        ]
        for value, code in cases:
            with self.assertRaises(RefusalError) as caught:
                canonicalize(value)
            self.assertEqual(caught.exception.code, code, value)
        deep = current = []
        for _ in range(150):
            nxt = []
            current.append(nxt)
            current = nxt
        with self.assertRaises(RefusalError) as caught:
            canonicalize(deep)
        self.assertEqual(caught.exception.code, "excessive-nesting")
        # Shared acyclic substructure is admitted.
        shared = [1, 2]
        self.assertEqual(canonical_json([shared, shared]),
                         canonical_json([[1, 2], [1, 2]]))


class LawFingerprintTests(unittest.TestCase):
    def fingerprint(self, **overrides):
        fields = dict(
            law="comm", relation="eq", direction="eq_forward",
            restrictions=("y-nonneg", "x-nonneg"),
            subject=ident([P("Aleph")], [P("add")], "add-key"),
            substitution_signature={"x": 0, "y": (1, 2)},
        )
        fields.update(overrides)
        return LawFingerprint.of_subject(**fields)

    def test_match_is_candidate_only_never_verified(self):
        left, right = self.fingerprint(), self.fingerprint()
        self.assertEqual(left.fingerprint(), right.fingerprint())
        self.assertEqual(law_candidate_match(left, right), "candidate")
        self.assertNotIn("verified", LawFingerprint.match_status_vocabulary)

    def test_module_name_boundary_in_preimage(self):
        # Regression: A.B/C vs A/B.C must not share a fingerprint.
        left = self.fingerprint(subject=ident([P("A"), P("B")], [P("C")], "k"))
        right = self.fingerprint(subject=ident([P("A")], [P("B"), P("C")], "k"))
        self.assertNotEqual(left.fingerprint(), right.fingerprint())
        self.assertFalse(left.same_declaration(right))
        # Structural signature is subject-free: still a candidate pair.
        self.assertEqual(law_candidate_match(left, right), "candidate")
        self.assertEqual(left.structural_signature(),
                         right.structural_signature())

    def test_identity_is_not_similarity(self):
        left = self.fingerprint()
        other_decl = self.fingerprint(
            subject=ident([P("Aleph")], [P("add_comm")], "other-key"))
        self.assertNotEqual(left.fingerprint(), other_decl.fingerprint())
        self.assertEqual(law_candidate_match(left, other_decl), "candidate")
        signature = StructuralLawSignature(
            law="comm", relation="eq", direction="eq_forward",
            restrictions=("x-nonneg", "y-nonneg"),
            substitution_signature={"x": 0, "y": (1, 2)})
        self.assertEqual(signature.match_status(
            left.structural_signature()), "candidate")
        self.assertNotIn("verified",
                         StructuralLawSignature.match_status_vocabulary)

    def test_restriction_order_and_dict_order_do_not_move_fingerprint(self):
        left = self.fingerprint()
        right = self.fingerprint(
            restrictions=("x-nonneg", "y-nonneg"),
            substitution_signature={"y": (1, 2), "x": 0})
        self.assertEqual(left.fingerprint(), right.fingerprint())
        # Tuple vs list in the signature is a real distinction now.
        listed = self.fingerprint(
            substitution_signature={"x": 0, "y": [1, 2]})
        self.assertNotEqual(left.fingerprint(), listed.fingerprint())

    def test_seam_difference_changes_fingerprint(self):
        left = self.fingerprint()
        right = self.fingerprint(
            subject=ident([], [P("Aleph"), Q("add")], "add-key"))
        self.assertNotEqual(left.fingerprint(), right.fingerprint())

    def test_direction_and_substitution_move_fingerprint(self):
        left = self.fingerprint()
        self.assertEqual(
            law_candidate_match(left, self.fingerprint(direction="eq_reverse")),
            "no-candidate")
        self.assertEqual(
            law_candidate_match(
                left, self.fingerprint(substitution_signature={"x": 1})),
            "no-candidate")

    def test_float_in_signature_refused(self):
        with self.assertRaises(RefusalError) as caught:
            self.fingerprint(substitution_signature={"x": 0.5})
        self.assertEqual(caught.exception.code, "float-refused")

    def test_mutation_cannot_move_fingerprint(self):
        signature = {"x": [1, 2]}
        fp = self.fingerprint(substitution_signature=signature)
        before = fp.fingerprint()
        signature["x"].append(3)
        self.assertEqual(fp.fingerprint(), before)
        preimage = fp.preimage()
        preimage["substitution_signature"]["x"].append(99)
        preimage["restrictions"].append("hacked")
        self.assertEqual(fp.fingerprint(), before)
        returned = fp.substitution_signature
        returned["x"].append(7)
        self.assertEqual(fp.fingerprint(), before)


class TransportRecordTests(unittest.TestCase):
    def test_shape_complete_never_verified(self):
        record = complete_transport()
        self.assertTrue(record.shape_complete)
        self.assertTrue(record.record_complete)
        self.assertFalse(hasattr(record, "verified"))
        completeness = record.completeness()
        self.assertEqual(completeness["status"], "shape-complete")
        self.assertTrue(completeness["shape_complete"])
        self.assertEqual(completeness["replay_status"], "caller-asserted")
        self.assertEqual(completeness["checked_status"], "unresolved")
        self.assertNotIn("verified", str(completeness))
        self.assertIsNone(record.refusal())
        self.assertEqual(record.content_key(),
                         complete_transport().content_key())
        self.assertNotEqual(
            record.content_key(),
            complete_transport(residuals=("leftover",)).content_key())

    def test_replay_claim_cannot_self_authorize(self):
        record = complete_transport(replay_claimed=True)
        self.assertEqual(record.replay_status, "caller-asserted")
        with self.assertRaises(RefusalError) as caught:
            record.promote_to_checked()
        self.assertEqual(caught.exception.code, "checked-replay-unresolved")
        with self.assertRaises(RefusalError):
            record.promote_to_checked(checker_evidence=True)
        with self.assertRaises(RefusalError):
            record.promote_to_checked(checker_evidence={"replayed": True})

    def test_missing_adapter_refused_for_distinct_endpoints(self):
        record = complete_transport(adapter_tree=None)
        self.assertIn("missing-adapter", record.refusals())
        self.assertFalse(record.shape_complete)

    def test_identical_endpoints_do_not_imply_identity(self):
        same = ident([P("M")], [P("f")], "k")
        identity = complete_transport(src=same, dst=same, adapter_tree=None)
        self.assertTrue(identity.shape_complete)
        # Claimed endomorphism/automorphism on identical endpoints is
        # representable; no fabricated distinct exact key is required.
        loop = complete_transport(src=same, dst=same)
        self.assertTrue(loop.shape_complete)
        self.assertNotEqual(identity.content_key(), loop.content_key())

    def test_identity_shaped_adapter_for_distinct_endpoints_representable(self):
        # Distinct identities do not imply identity-shaped adapter is
        # impossible (claimed rename/unfolding); shape records the claim.
        record = complete_transport(adapter_tree=["identity"])
        self.assertTrue(record.shape_complete)
        self.assertTrue(record.adapter_is_identity_claimed)

    def test_partial_environment_refused(self):
        for kind in ("partial-replay-fingerprint", None, "full", ""):
            record = complete_transport(environment_kind=kind)
            self.assertIn("environment-not-full-manifest", record.refusals())

    def test_sorry_axiom_refused(self):
        self.assertIn("sorry-axiom",
                      complete_transport(axioms=("propext", "sorryAx")).refusals())
        self.assertIn("sorry-axiom",
                      complete_transport(axioms=("Lean.sorryAx",)).refusals())

    def test_undischarged_and_extra_obligations_refused(self):
        self.assertIn("undischarged-obligations",
                      complete_transport(discharged=()).refusals())
        self.assertIn("discharged-not-obligated",
                      complete_transport(
                          discharged=("obligation-1", "invented")).refusals())

    def test_undeclared_residuals_distinct_from_declared_none(self):
        undeclared = complete_transport(residuals=None)
        declared_none = complete_transport(residuals=())
        self.assertIn("undeclared-residuals", undeclared.refusals())
        self.assertNotIn("undeclared-residuals", declared_none.refusals())
        self.assertNotEqual(undeclared.content_key(),
                            declared_none.content_key())

    def test_bool_negative_and_float_costs_refused(self):
        for bad in (True, -1, 1.5, "3"):
            record = complete_transport(adapter_cost=bad)
            self.assertIn("invalid-cost:adapter_cost", record.refusals())
            self.assertFalse(record.shape_complete)

    def test_relation_direction_replay_toolchain_refused(self):
        self.assertIn("invalid-relation",
                      complete_transport(relation="similar").refusals())
        self.assertIn("invalid-direction",
                      complete_transport(direction="sideways").refusals())
        self.assertIn("replay-not-claimed",
                      complete_transport(replay_claimed=False).refusals())
        self.assertIn("replay-not-claimed",
                      complete_transport(replay_claimed=1).refusals())
        self.assertIn("missing-toolchain",
                      complete_transport(toolchain=None).refusals())

    def test_malformed_fields_stable_refusals_not_exceptions(self):
        # Regression: relation=[] raised TypeError (unhashable).
        self.assertIn("invalid-relation",
                      complete_transport(relation=[]).refusals())
        self.assertIn("invalid-direction",
                      complete_transport(direction=[]).refusals())
        self.assertIn("invalid-relation",
                      complete_transport(relation={"x"}).refusals())
        self.assertIn("invalid-src",
                      complete_transport(src=["not", "identity"]).refusals())
        cyclic = []
        cyclic.append(cyclic)
        record = complete_transport(adapter_tree=cyclic)
        self.assertIn("invalid-adapter", record.refusals())
        with self.assertRaises(RefusalError) as caught:
            record.content_key()
        self.assertEqual(caught.exception.code, "not-content-addressable")
        self.assertIn("invalid-context",
                      complete_transport(context=[("x", ["Nat"])]).refusals())
        self.assertIn("invalid-axioms",
                      complete_transport(axioms="propext").refusals())
        self.assertIn("invalid-residuals",
                      complete_transport(residuals="leftover").refusals())
        self.assertIn("invalid-obligations",
                      complete_transport(obligations=["o"]).refusals())

    def test_all_relations_and_directions_accepted(self):
        for relation in ("transport", "equivalence", "definitional-equality",
                         "logical-equivalence", "refinement"):
            for direction in ("forward", "backward", "bidirectional"):
                record = complete_transport(relation=relation,
                                            direction=direction)
                self.assertTrue(record.shape_complete, (relation, direction))

    def test_bad_context_refused(self):
        duplicate = complete_transport(
            context=(("x", ["const", "Nat"]), ("x", ["const", "Int"])))
        self.assertIn("invalid-context", duplicate.refusals())
        malformed = complete_transport(context=(("x",),))
        self.assertIn("invalid-context", malformed.refusals())

    def test_mutation_cannot_move_record(self):
        tree = ["app", ["const", "f"]]
        obligations = [["o"]]
        record = complete_transport(adapter_tree=tree,
                                    obligations=(obligations,),
                                    discharged=(obligations,))
        before_key = record.content_key()
        before_refusals = record.refusals()
        tree[1][1] = "g"
        obligations.append("x")
        self.assertEqual(record.content_key(), before_key)
        self.assertEqual(record.refusals(), before_refusals)
        returned = record.adapter_tree
        returned[1][1] = "hacked"
        self.assertEqual(record.content_key(), before_key)
        self.assertTrue(record.shape_complete)


class ObstructionTests(unittest.TestCase):
    def test_claimed_obstruction_is_not_checked(self):
        record = make_obstruction(
            report_left="A.B.C", report_right="A.B.C",
            demand_left=["A", "B", "C"], demand_right=["A", "B.C"],
            demand_class="component-boundaries", scope="witness-paths",
            left="abc", right="aQuoted", carrier=["abc", "aQuoted"])
        self.assertIsInstance(record, ObstructionRecord)
        self.assertEqual(record.status, "claimed")
        self.assertFalse(record.checked)
        self.assertEqual(record.evidence_class, "caller-asserted")
        self.assertEqual(len(record.content_key()), 64)

    def test_missing_witnesses_claimed_only_with_sentinel(self):
        record = make_obstruction(report_left="r", report_right="r",
                                  demand_left=1, demand_right=2,
                                  demand_class="d", scope="s")
        self.assertIs(record.left, MISSING)
        self.assertIs(record.right, MISSING)
        self.assertFalse(record.checked)
        # None is a present value, distinct from MISSING.
        none_left = make_obstruction(report_left="r", report_right="r",
                                     demand_left=1, demand_right=2,
                                     demand_class="d", scope="s",
                                     left=None, right="b")
        self.assertIsNone(none_left.left)
        self.assertNotEqual(record.content_key(), none_left.content_key())
        # Carrier supplied: missing witnesses do not bypass it.
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="r", report_right="r",
                             demand_left=1, demand_right=2,
                             demand_class="d", scope="s", carrier=["a", "b"])
        self.assertEqual(caught.exception.code, "missing-witness")

    def test_same_element_both_witnesses_refused(self):
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="r", report_right="r",
                             demand_left=1, demand_right=2,
                             demand_class="d", scope="s",
                             left="a", right="a", carrier=["a", "b"])
        self.assertEqual(caught.exception.code, "witnesses-not-distinct")
        # Canonical distinctness: True and 1 are distinct witnesses.
        record = make_obstruction(report_left="r", report_right="r",
                                  demand_left=1, demand_right=2,
                                  demand_class="d", scope="s",
                                  left=True, right=1, carrier=[True, 1])
        self.assertEqual(record.left, True)

    def test_reports_differ_and_demands_equal_refused(self):
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="x", report_right="y",
                             demand_left=1, demand_right=2,
                             demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "reports-differ")
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="x", report_right="x",
                             demand_left=1, demand_right=1,
                             demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "demands-equal")
        # Typed equality: Fraction(1,1) demand vs 1 demand differ.
        record = make_obstruction(report_left="x", report_right="x",
                                  demand_left=Fraction(1, 1), demand_right=1,
                                  demand_class="d", scope="s")
        self.assertEqual(record.demand_left, Fraction(1, 1))

    def test_empty_carrier_no_witness(self):
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="x", report_right="x",
                             demand_left=1, demand_right=2,
                             demand_class="d", scope="s", carrier=[])
        self.assertEqual(caught.exception.code, "empty-carrier")
        with self.assertRaises(RefusalError):
            make_checked_obstruction([], [], [], left="a", right="b")

    def test_witness_not_in_carrier_refused(self):
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="x", report_right="x",
                             demand_left=1, demand_right=2,
                             demand_class="d", scope="s",
                             left="ghost", right="a", carrier=["a", "b"])
        self.assertEqual(caught.exception.code, "witness-not-in-carrier")

    def test_checked_obstruction_evaluates_maps(self):
        carrier = ["a", "b", "c"]
        checked = make_checked_obstruction(
            carrier, [0, 0, 1], ["x", "y", "x"],
            left="a", right="b", demand_class="label")
        self.assertIsInstance(checked, CheckedObstructionRecord)
        self.assertTrue(checked.checked)
        self.assertEqual(checked.status, "checked-finite")
        self.assertEqual(checked.report_value, 0)
        self.assertEqual((checked.demand_left, checked.demand_right),
                         ("x", "y"))
        # Caller-asserted values cannot mint a checked record: evaluated
        # reports differing / demands agreeing refuse.
        with self.assertRaises(RefusalError) as caught:
            make_checked_obstruction(carrier, [0, 1, 1], ["x", "y", "x"],
                                     left="a", right="b")
        self.assertEqual(caught.exception.code, "reports-differ")
        with self.assertRaises(RefusalError) as caught:
            make_checked_obstruction(carrier, [0, 0, 1], ["x", "x", "y"],
                                     left="a", right="b")
        self.assertEqual(caught.exception.code, "demands-equal")
        with self.assertRaises(RefusalError) as caught:
            make_checked_obstruction(carrier, [0, 0, 1], ["x", "y", "x"],
                                     left="a", right="a")
        self.assertEqual(caught.exception.code, "witnesses-not-distinct")
        with self.assertRaises(RefusalError) as caught:
            make_checked_obstruction(carrier, [0, 0, 1], ["x", "y", "x"])
        self.assertEqual(caught.exception.code, "missing-witness")
        with self.assertRaises(RefusalError) as caught:
            make_checked_obstruction(carrier, [0, 0, 1], ["x", "y", "x"],
                                     left="ghost", right="b")
        self.assertEqual(caught.exception.code, "witness-not-in-carrier")
        # Direct construction cannot self-mint checked status.
        with self.assertRaises(RefusalError):
            CheckedObstructionRecord(
                _mint=None, left="a", right="b", report_value=0,
                demand_left="x", demand_right="y", carrier=carrier,
                demand_class="d", scope="s")

    def test_obstruction_mutation_cannot_move_record(self):
        demand = [1, [2]]
        record = make_obstruction(
            report_left="r", report_right="r", demand_left=demand,
            demand_right=[9], demand_class="d", scope="s",
            left="a", right="b", carrier=["a", "b"])
        before = record.content_key()
        demand[1].append(3)
        self.assertEqual(record.content_key(), before)
        returned = record.demand_left
        returned[1].append(99)
        self.assertEqual(record.content_key(), before)

    def test_route_proposed_vs_checked(self):
        failed = complete_transport(residuals=None)
        proposed = route_failed_transport(
            failed, report_left="r", report_right="r",
            demand_left=1, demand_right=2,
            demand_class="residual", scope="finite")
        self.assertEqual(proposed.status, "claimed")
        self.assertFalse(proposed.checked)
        self.assertEqual(proposed.transport_content_key,
                         failed.content_key())
        checked = route_failed_transport(
            failed, carrier=["a", "b"], report=[0, 0], demand=[1, 2],
            left="a", right="b", demand_class="residual", scope="finite")
        self.assertEqual(checked.status, "checked-finite")
        self.assertTrue(checked.checked)
        self.assertEqual(checked.transport_content_key, failed.content_key())
        # Shape-complete records can also be routed: shape is not success.
        complete = complete_transport()
        checked_complete = route_failed_transport(
            complete, carrier=["a", "b"], report=[0, 0], demand=[1, 2],
            left="a", right="b", demand_class="d", scope="s")
        self.assertTrue(checked_complete.checked)
        # Partial checked inputs refuse rather than downgrading silently.
        # Carrier alone (no maps, no claimed values) is the proposed
        # route missing its claimed values; explicit checked mode with
        # carrier alone is incomplete checked input.
        with self.assertRaises(RefusalError) as caught:
            route_failed_transport(
                failed, carrier=["a", "b"], left="a", right="b",
                demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "missing-claimed-values")
        with self.assertRaises(RefusalError) as caught:
            route_failed_transport(
                failed, mode="checked", carrier=["a", "b"],
                left="a", right="b", demand_class="d", scope="s")
        self.assertEqual(caught.exception.code,
                         "incomplete-checked-obstruction-input")


class FiniteKernelTests(unittest.TestCase):
    def test_kernel_pattern_canonical_partition(self):
        carrier = ["a", "b", "c", "d"]
        self.assertEqual(kernel_pattern(carrier, [0, 1, 0, 0]),
                         (("a", "c", "d"), ("b",)))
        self.assertEqual(kernel_pattern(carrier, lambda x: x in "ab"),
                         (("a", "b"), ("c", "d")))
        self.assertEqual(kernel_pattern([], []), ())
        # Carrier order does not move the canonical partition.
        self.assertEqual(kernel_pattern(["d", "c", "b", "a"], [0, 0, 1, 0]),
                         kernel_pattern(carrier, [0, 1, 0, 0]))

    def test_joint_equals_meet_exactly_ordering_counterexample(self):
        carrier = ["a", "b", "c", "d"]
        report = [0, 1, 0, 1]
        demand = [0, 1, 1, 0]
        joint = joint_pattern(carrier, report, demand)
        meet = meet_partitions(kernel_pattern(carrier, report),
                               kernel_pattern(carrier, demand))
        self.assertEqual(joint, meet)
        self.assertEqual(joint, (("a",), ("b",), ("c",), ("d",)))

    def test_joint_pattern_is_least_repair(self):
        carrier = ["a", "b", "c", "d"]
        report = [0, 0, 1, 1]
        demand = [0, 1, 0, 1]
        joint = joint_pattern(carrier, report, demand)
        self.assertTrue(partition_refines(
            joint, kernel_pattern(carrier, report)))
        self.assertTrue(partition_refines(
            joint, kernel_pattern(carrier, demand)))
        coarser = joint_pattern(carrier, report, [0, 0, 0, 0])
        self.assertEqual(coarser, kernel_pattern(carrier, report))

    def test_meet_partitions_malformed_refused(self):
        for left, right in [
                ((("a",), ("b",)), (("a",), ("c",))),
                ((("a", "a"),), (("a",),)),
                ([["a"], 123], [["a"]]),
                ("ab", [["a"], ["b"]]),
                ([["a"], []], [["a"]]),
                (None, [["a"]]),
                ([["a"], ["a"]], [["a"]]),
        ]:
            with self.assertRaises(RefusalError) as caught:
                meet_partitions(left, right)
            self.assertEqual(caught.exception.code, "invalid-partition",
                             (left, right))

    def test_factors_with_decoder(self):
        result = factors_finite(["a", "b", "c"], [0, 1, 0],
                                ["even", "odd", "even"])
        self.assertTrue(result)
        self.assertTrue(result.factors)
        self.assertFalse(result.vacuous)
        self.assertEqual(result.decoder, {0: "even", 1: "odd"})
        self.assertEqual(result.decoder[0], "even")
        self.assertIsNone(result.obstruction_pair)

    def test_factors_decoder_typed_collisions(self):
        # Regressions: bool/int, Fraction/int, unhashable vs its JSON.
        result = factors_finite(["a", "b"], [True, 1], ["X", "Y"])
        self.assertTrue(result.factors)
        self.assertEqual(result.decoder[True], "X")
        self.assertEqual(result.decoder[1], "Y")
        self.assertEqual(len(result.decoder), 2)
        result = factors_finite(["a", "b"], [Fraction(1, 1), 1], ["X", "Y"])
        self.assertEqual(result.decoder[Fraction(1, 1)], "X")
        self.assertEqual(result.decoder[1], "Y")
        result = factors_finite(["a", "b"], [["x"], '["x"]'], ["X", "Y"])
        self.assertEqual(result.decoder[["x"]], "X")
        self.assertEqual(result.decoder['["x"]'], "Y")
        result = factors_finite(["a", "b"], [(1, 2), [1, 2]], ["X", "Y"])
        self.assertEqual(result.decoder[(1, 2)], "X")
        self.assertEqual(result.decoder[[1, 2]], "Y")
        # And a genuine collision under typed equality obstructs.
        result = factors_finite(["a", "b"], [True, True], ["X", "Y"])
        self.assertFalse(result.factors)

    def test_decoder_immutable_and_undefined_refused(self):
        decoder = Decoder([(["x"], [1]), (True, "t"), (1, "one")])
        self.assertEqual(decoder[["x"]], [1])
        returned = decoder[["x"]]
        returned.append(2)
        self.assertEqual(decoder[["x"]], [1])
        with self.assertRaises(TypeError):
            decoder[["y"]] = 3
        with self.assertRaises(RefusalError) as caught:
            decoder.decode("absent")
        self.assertEqual(caught.exception.code, "decoder-undefined")
        self.assertIn(True, decoder)
        self.assertIn(1, decoder)

    def test_factors_obstruction_pair_checked(self):
        result = factors_finite(["a", "b", "c"], [0, 0, 1],
                                ["x", "y", "x"], demand_class="label")
        self.assertFalse(result)
        self.assertIsNone(result.decoder)
        self.assertEqual(result.obstruction_pair, ("a", "b"))
        self.assertEqual(result.obstruction.demand_class, "label")
        self.assertEqual(result.obstruction.left, "a")
        self.assertTrue(result.obstruction.checked)
        self.assertEqual(result.obstruction.status, "checked-finite")

    def test_factors_empty_carrier_vacuous(self):
        result = factors_finite([], [], [])
        self.assertTrue(result.factors)
        self.assertTrue(result.vacuous)
        self.assertEqual(len(result.decoder), 0)
        self.assertIsNone(result.obstruction)

    def test_carrier_malformed_bound_and_duplicates_refused(self):
        with self.assertRaises(RefusalError) as caught:
            kernel_pattern(list(range(10001)), [0] * 10001)
        self.assertEqual(caught.exception.code, "carrier-too-large")
        with self.assertRaises(RefusalError) as caught:
            kernel_pattern(["a", "a"], [0, 1])
        self.assertEqual(caught.exception.code, "duplicate-carrier-element")
        # True and 1 are canonically distinct carrier elements.
        self.assertEqual(len(kernel_pattern([True, 1], [0, 0])), 1)
        for bad_carrier in (None, "ab", {"a": 1}, {"a", "b"}, 3):
            with self.assertRaises(RefusalError) as caught:
                kernel_pattern(bad_carrier, [])
            self.assertEqual(caught.exception.code, "invalid-carrier",
                             bad_carrier)
        with self.assertRaises(RefusalError):
            kernel_pattern(["a", "b"], [0])
        with self.assertRaises(RefusalError) as caught:
            kernel_pattern(["a"], [0.5])
        self.assertEqual(caught.exception.code, "float-refused")
        with self.assertRaises(RefusalError) as caught:
            kernel_pattern(["a"], lambda x: 1 / 0)
        self.assertEqual(caught.exception.code, "report-evaluation-failed")

    def test_exhaustive_boolean_carriers_1_to_4(self):
        """All Boolean report/demand assignments, carrier sizes 1..4:
        sum 4^n = 4+16+64+256 = 340 cases.  Joint refines both kernels,
        is the coarsest common refinement, equals their meet exactly,
        and factors yields a valid decoder or a valid checked
        obstruction."""
        checked_cases = 0
        for n in range(1, 5):
            carrier = [f"x{i}" for i in range(n)]
            for report in itertools.product([0, 1], repeat=n):
                for demand in itertools.product([0, 1], repeat=n):
                    checked_cases += 1
                    report_kernel = kernel_pattern(carrier, list(report))
                    demand_kernel = kernel_pattern(carrier, list(demand))
                    joint = joint_pattern(carrier, list(report), list(demand))
                    self.assertEqual(
                        joint, meet_partitions(report_kernel, demand_kernel))
                    self.assertTrue(partition_refines(joint, report_kernel))
                    self.assertTrue(partition_refines(joint, demand_kernel))
                    # Coarsest: any pair joint separates is separated by
                    # report or demand; any pair neither separates, joint
                    # keeps together.
                    joint_block = {}
                    for idx, block in enumerate(joint):
                        for element in block:
                            joint_block[element] = idx
                    for i in range(n):
                        for j in range(n):
                            same_joint = (joint_block[carrier[i]]
                                          == joint_block[carrier[j]])
                            self.assertEqual(
                                same_joint,
                                report[i] == report[j]
                                and demand[i] == demand[j])
                    # Factors iff ker(report) subset ker(demand) iff
                    # no obstruction witness exists (independent).
                    ker_subset = all(
                        report[i] != report[j] or demand[i] == demand[j]
                        for i in range(n) for j in range(n))
                    result = factors_finite(carrier, list(report),
                                            list(demand))
                    self.assertEqual(result.factors, ker_subset)
                    if result.factors:
                        for i in range(n):
                            self.assertEqual(
                                result.decoder[report[i]], demand[i])
                    else:
                        a, b = result.obstruction_pair
                        i, j = carrier.index(a), carrier.index(b)
                        self.assertNotEqual(a, b)
                        self.assertEqual(report[i], report[j])
                        self.assertNotEqual(demand[i], demand[j])
                        self.assertTrue(result.obstruction.checked)
                        # Independently revalidate the record fields.
                        obs = result.obstruction
                        self.assertEqual(obs.left, a)
                        self.assertEqual(obs.right, b)
                        self.assertEqual(obs.report_value, report[i])
                        self.assertEqual(obs.demand_left, demand[i])
                        self.assertEqual(obs.demand_right, demand[j])
                        self.assertEqual(obs.carrier, tuple(carrier))
        self.assertEqual(checked_cases, 340)


class CostTests(unittest.TestCase):
    def test_cost_vector_stays_a_vector_declared(self):
        vector = declared_cost_vector(complete_transport(), generator_cost=7,
                             substitution_cost=11)
        self.assertEqual(vector, CostVector(3, 2, 5, 7, 11))
        self.assertEqual(vector.as_tuple(), (3, 2, 5, 7, 11))
        self.assertFalse(hasattr(vector, "total"))
        account = cost_account(complete_transport(), generator_cost=7,
                               substitution_cost=11, denominator=8,
                               presentation="declared-presentation-v1")
        self.assertEqual(account.status, "declared-not-measured")
        self.assertTrue(account.shape_complete)
        self.assertEqual(account.denominator, 8)
        self.assertFalse(account.zero_declared)

    def test_declared_costs_available_for_incomplete_record(self):
        # Declared costs are not gated on shape completeness, and shape
        # completeness does not verify them.
        incomplete = complete_transport(residuals=None)
        self.assertFalse(incomplete.shape_complete)
        self.assertEqual(declared_cost_vector(incomplete, generator_cost=0, substitution_cost=0), CostVector(3, 2, 5, 0, 0))
        account = cost_account(incomplete, generator_cost=0, substitution_cost=0)
        self.assertFalse(account.shape_complete)
        self.assertEqual(account.status, "declared-not-measured")
        self.assertEqual(declared_collection_ratio(incomplete, 10, generator_cost=0, substitution_cost=0),
                         Fraction(1, 1))

    def test_exact_declared_ratio_reduced(self):
        record = complete_transport()  # 3 + 2 + 5, plus 7 + 11 = 28
        ratio = declared_collection_ratio(record, 8, generator_cost=7,
                                 substitution_cost=11)
        self.assertEqual(ratio, Fraction(7, 2))
        self.assertIsInstance(ratio, Fraction)
        self.assertEqual(declared_ratio_exact(record, 8, generator_cost=7,
                                     substitution_cost=11), [7, 2])

    def test_ratio_carries_different_information_than_vector(self):
        left = complete_transport(adapter_cost=10, residual_cost=0,
                                  certificate_cost=0)
        right = complete_transport(adapter_cost=0, residual_cost=0,
                                   certificate_cost=10)
        self.assertNotEqual(declared_cost_vector(left, generator_cost=0, substitution_cost=0), declared_cost_vector(right, generator_cost=0, substitution_cost=0))
        self.assertEqual(declared_collection_ratio(left, 10, generator_cost=0, substitution_cost=0),
                         declared_collection_ratio(right, 10, generator_cost=0, substitution_cost=0))

    def test_zero_declared_costs_do_not_establish_cost_free(self):
        record = complete_transport(adapter_cost=0, residual_cost=0,
                                    certificate_cost=0)
        account = cost_account(record, generator_cost=0, substitution_cost=0)
        self.assertTrue(account.zero_declared)
        self.assertEqual(account.status, "declared-not-measured")
        self.assertEqual(declared_collection_ratio(record, 10, generator_cost=0, substitution_cost=0), Fraction(0, 1))

    def test_ratio_refuses_zero_bool_and_float_denominator(self):
        for bad in (0, -3, True, 2.0):
            with self.assertRaises(RefusalError) as caught:
                declared_collection_ratio(complete_transport(), bad, generator_cost=0, substitution_cost=0)
            self.assertEqual(caught.exception.code, "invalid-denominator")

    def test_cost_vector_refuses_bool_and_float_cost(self):
        with self.assertRaises(RefusalError):
            CostVector(adapter=True, residual=0, certificate=0,
                       generator=0, substitution=0)
        with self.assertRaises(RefusalError):
            CostVector(adapter=1.5, residual=0, certificate=0,
                       generator=0, substitution=0)
        with self.assertRaises(RefusalError):
            declared_cost_vector(complete_transport(), generator_cost=-1, substitution_cost=0)
        with self.assertRaises(RefusalError):
            declared_cost_vector(complete_transport(adapter_cost=1.5), generator_cost=0, substitution_cost=0)


HUGE = 10 ** 5000


class AuditDefectRepairTests(unittest.TestCase):
    """D1-D5 audit defects: huge ints, proposed-with-carrier routing,
    inadmissible equality, Decoder.get / result invariants, and bounds
    before materialization with witness-only evaluation."""

    # -- D1: huge integers refuse stably, never bare ValueError --------
    def test_huge_int_canonical_refusal_and_boundary(self):
        for value in (HUGE, -HUGE, [HUGE], {"k": HUGE}, (HUGE,),
                      Fraction(HUGE, 3), Fraction(3, HUGE),
                      {HUGE: "non-string huge key"}):
            with self.assertRaises(RefusalError) as caught:
                canonical_json(value)
            self.assertIn(caught.exception.code,
                          ("value-too-large", "non-string-key"), type(value))
        with self.assertRaises(RefusalError) as caught:
            canonical_json(HUGE)
        self.assertEqual(caught.exception.code, "value-too-large")
        # Boundary: exactly MAX bits admitted, one bit more refused.
        admitted = 2 ** MAX_CANONICAL_INT_BITS - 1
        self.assertEqual(canonicalize(admitted), ["int", admitted])
        self.assertTrue(canonical_json(admitted))
        with self.assertRaises(RefusalError) as caught:
            canonicalize(2 ** MAX_CANONICAL_INT_BITS)
        self.assertEqual(caught.exception.code, "value-too-large")

    def test_huge_int_report_carrier_adapter_cost(self):
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left=HUGE, report_right=HUGE,
                             demand_left=1, demand_right=2,
                             demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "value-too-large")
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="r", report_right="r",
                             demand_left=Fraction(HUGE, 1), demand_right=2,
                             demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "value-too-large")
        for carrier, report in (([HUGE], [0]), (["a"], [HUGE])):
            with self.assertRaises(RefusalError) as caught:
                kernel_pattern(carrier, report)
            self.assertEqual(caught.exception.code, "value-too-large")
        # Adapter: recorded inadmissible, refused by taxonomy, no key,
        # and crucially not shape-complete.
        record = complete_transport(adapter_tree=["app", HUGE])
        self.assertIn("invalid-adapter", record.refusals())
        self.assertFalse(record.shape_complete)
        with self.assertRaises(RefusalError) as caught:
            record.content_key()
        self.assertEqual(caught.exception.code, "not-content-addressable")
        # Cost: same discipline; direct cost APIs say value-too-large.
        record = complete_transport(adapter_cost=HUGE)
        self.assertIn("invalid-cost:adapter_cost", record.refusals())
        self.assertFalse(record.shape_complete)
        with self.assertRaises(RefusalError) as caught:
            record.content_key()
        self.assertEqual(caught.exception.code, "not-content-addressable")
        for build in (
                lambda: CostVector(HUGE, 0, 0, 0, 0),
                lambda: declared_cost_vector(record, generator_cost=0, substitution_cost=0),
                lambda: declared_cost_vector(complete_transport(),
                                    generator_cost=HUGE, substitution_cost=0),
                lambda: declared_collection_ratio(complete_transport(), HUGE, generator_cost=0, substitution_cost=0),
                lambda: cost_account(complete_transport(), denominator=HUGE, generator_cost=0, substitution_cost=0),
        ):
            with self.assertRaises(RefusalError) as caught:
                build()
            self.assertEqual(caught.exception.code, "value-too-large")

    def test_subclass_identification_with_bases(self):
        # Documented equivalence: subclass identity is not recorded.
        class Colour(enum.IntEnum):
            RED = 1

        class Word(str):
            pass

        class Bag(list):
            pass

        class Table(dict):
            pass

        class Ratio(Fraction):
            pass

        point = namedtuple("Point", ["x", "y"])(1, 2)
        self.assertTrue(canonical_equal(Colour.RED, 1))
        self.assertTrue(canonical_equal(Word("a"), "a"))
        self.assertTrue(canonical_equal(Bag([1]), [1]))
        self.assertTrue(canonical_equal(point, (1, 2)))
        self.assertTrue(canonical_equal(Table(a=1), {"a": 1}))
        self.assertTrue(canonical_equal(Ratio(1, 2), Fraction(1, 2)))
        # ...while base-type distinctions remain.
        self.assertFalse(canonical_equal(Colour.RED, True))
        self.assertFalse(canonical_equal(Bag([1]), (1,)))
        # Snapshots thaw as base types.
        record = make_obstruction(
            report_left=Colour.RED, report_right=1,
            demand_left=Bag([1]), demand_right=[2],
            demand_class="d", scope="s")
        self.assertIs(type(record.report_left), int)
        self.assertIs(type(record.demand_left), list)

    # -- D2: proposed-with-carrier, explicit mode, no downgrade --------
    def test_route_proposed_with_carrier_ghost_witnesses(self):
        failed = complete_transport(residuals=None)
        for kwargs in ({}, {"mode": "proposed"}):
            proposed = route_failed_transport(
                failed, report_left="r", report_right="r",
                demand_left=1, demand_right=2, left="a", right="b",
                carrier=["a", "b"], demand_class="d", scope="s", **kwargs)
            self.assertEqual(proposed.status, "claimed")
            self.assertFalse(proposed.checked)
            self.assertEqual(proposed.transport_content_key,
                             failed.content_key())
        # Ghost witnesses are checked against the carrier.
        with self.assertRaises(RefusalError) as caught:
            route_failed_transport(
                failed, report_left="r", report_right="r",
                demand_left=1, demand_right=2, left="ghost", right="b",
                carrier=["a", "b"], demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "witness-not-in-carrier")
        with self.assertRaises(RefusalError) as caught:
            route_failed_transport(
                failed, report_left="r", report_right="r",
                demand_left=1, demand_right=2,
                carrier=["a", "b"], demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "missing-witness")

    def test_route_partial_checked_never_downgrades(self):
        failed = complete_transport(residuals=None)
        claimed = dict(report_left="r", report_right="r",
                       demand_left=1, demand_right=2)
        cases = [
            # Partial checked maps + claimed values: ambiguous, not a
            # silent proposed downgrade.
            (dict(carrier=["a", "b"], report=[0, 0], left="a", right="b",
                  **claimed), "ambiguous-route-input"),
            # Full checked inputs + claimed values: ambiguous.
            (dict(carrier=["a", "b"], report=[0, 0], demand=[1, 2],
                  left="a", right="b", **claimed), "ambiguous-route-input"),
            # Explicit proposed with maps / explicit checked with claimed.
            (dict(mode="proposed", report=[0, 0], **claimed),
             "ambiguous-route-input"),
            (dict(mode="checked", carrier=["a", "b"], report=[0, 0],
                  demand=[1, 2], left="a", right="b", **claimed),
             "ambiguous-route-input"),
            # Partial checked, no claimed values: incomplete.
            (dict(carrier=["a", "b"], report=[0, 0], left="a", right="b"),
             "incomplete-checked-obstruction-input"),
            (dict(report=[0, 0], demand=[1, 2], left="a", right="b"),
             "incomplete-checked-obstruction-input"),
            (dict(mode="sideways", **claimed), "invalid-route-mode"),
        ]
        for kwargs, code in cases:
            with self.assertRaises(RefusalError) as caught:
                route_failed_transport(failed, demand_class="d", scope="s",
                                       **kwargs)
            self.assertEqual(caught.exception.code, code, kwargs)
        # Explicit checked mode, clean inputs, still checks.
        checked = route_failed_transport(
            failed, mode="checked", carrier=["a", "b"], report=[0, 0],
            demand=[1, 2], left="a", right="b",
            demand_class="d", scope="s")
        self.assertTrue(checked.checked)

    # -- D3: inadmissible records are not equal -------------------------
    def test_inadmissible_records_compare_equal_only_to_themselves(self):
        cyclic = []
        cyclic.append(cyclic)
        cyclic_record = complete_transport(adapter_tree=cyclic)
        cyclic_again = complete_transport(adapter_tree=cyclic)
        float_record = complete_transport(adapter_tree=[0.5])
        huge_record = complete_transport(adapter_cost=HUGE)
        self.assertEqual(cyclic_record, cyclic_record)  # identity
        self.assertNotEqual(cyclic_record, float_record)
        self.assertNotEqual(cyclic_record, cyclic_again)
        self.assertNotEqual(cyclic_record, huge_record)
        self.assertNotEqual(cyclic_record, complete_transport())
        self.assertEqual(complete_transport(), complete_transport())
        self.assertNotEqual(complete_transport(), "not a record")

    # -- D4: Decoder.get and result/account invariants ------------------
    def test_decoder_get_returns_default_for_missing(self):
        decoder = Decoder([(["x"], 1), (True, "t"), (1, "one")])
        self.assertEqual(decoder.get(["x"]), 1)
        self.assertEqual(decoder.get(True), "t")
        self.assertIsNone(decoder.get("absent"))
        self.assertIsNone(decoder.get(["absent"]))
        self.assertEqual(decoder.get("absent", "fallback"), "fallback")
        # Inadmissible keys refuse stably; malformed is not missing.
        with self.assertRaises(RefusalError) as caught:
            decoder.get(0.5)
        self.assertEqual(caught.exception.code, "float-refused")
        with self.assertRaises(RefusalError) as caught:
            decoder.get(HUGE)
        self.assertEqual(caught.exception.code, "value-too-large")

    def test_factors_result_invariants_enforced(self):
        factoring = factors_finite(["a", "b"], [0, 1], ["x", "y"])
        self.assertEqual(
            FactorsResult(factors=True, decoder=factoring.decoder),
            factoring)
        self.assertTrue(FactorsResult(factors=True, decoder=Decoder(),
                                      vacuous=True).vacuous)
        obstructed = factors_finite(["a", "b"], [0, 0], ["x", "y"])
        self.assertEqual(
            FactorsResult(factors=False,
                          obstruction_pair=obstructed.obstruction_pair,
                          obstruction=obstructed.obstruction),
            obstructed)
        claimed = make_obstruction(report_left="r", report_right="r",
                                   demand_left=1, demand_right=2,
                                   demand_class="d", scope="s",
                                   left="a", right="b")
        invalid = [
            dict(factors=True, decoder=factoring.decoder,
                 obstruction=obstructed.obstruction,
                 obstruction_pair=obstructed.obstruction_pair),
            dict(factors=True, obstruction=obstructed.obstruction,
                 obstruction_pair=obstructed.obstruction_pair),
            dict(factors=False, decoder=factoring.decoder),
            dict(factors=True),
            dict(factors=False),
            dict(factors=1, decoder=factoring.decoder),
            dict(factors=True, decoder=factoring.decoder, vacuous=True),
            dict(factors=True, decoder=Decoder(), vacuous=False),
            dict(factors=False, obstruction=obstructed.obstruction,
                 obstruction_pair=("b", "a")),
            dict(factors=False, obstruction=obstructed.obstruction,
                 obstruction_pair=["a", "b"]),
            dict(factors=False, obstruction=claimed,
                 obstruction_pair=("a", "b")),
            dict(factors=True, decoder={"not": "a decoder"}),
        ]
        for kwargs in invalid:
            with self.assertRaises(RefusalError) as caught:
                FactorsResult(**kwargs)
            self.assertEqual(caught.exception.code,
                             "invalid-factors-result", kwargs)

    def test_cost_account_invariants_enforced(self):
        vector = CostVector(3, 2, 5, 0, 0)
        account = CostAccount(vector=vector)
        self.assertEqual(account.status, "declared-not-measured")
        for status in ("measured", "verified", "", None, 1):
            with self.assertRaises(RefusalError) as caught:
                CostAccount(vector=vector, status=status)
            self.assertEqual(caught.exception.code, "invalid-cost-status")
        invalid = [
            (dict(vector=(3, 2, 5, 0, 0)), "invalid-cost-account"),
            (dict(vector=vector, shape_complete=1), "invalid-cost-account"),
            (dict(vector=vector, presentation=""), "invalid-presentation"),
            (dict(vector=vector, denominator=0), "invalid-denominator"),
            (dict(vector=vector, denominator=HUGE), "value-too-large"),
        ]
        for kwargs, code in invalid:
            with self.assertRaises(RefusalError) as caught:
                CostAccount(**kwargs)
            self.assertEqual(caught.exception.code, code, kwargs)

    # -- D5: bounds before materialization, witness-only evaluation ----
    def test_carrier_range_bound_before_materialization(self):
        for carrier in (range(10 ** 12), range(0, HUGE), range(HUGE, 0, -1),
                        list(range(10001))):
            with self.assertRaises(RefusalError) as caught:
                kernel_pattern(carrier, [])
            self.assertEqual(caught.exception.code, "carrier-too-large")
        with self.assertRaises(RefusalError) as caught:
            kernel_pattern(["a"], range(10 ** 12))
        self.assertEqual(caught.exception.code, "values-length-mismatch")
        # In-bound range carriers/values still work.
        self.assertEqual(kernel_pattern(range(3), range(3)),
                         ((0,), (1,), (2,)))

    def test_partition_total_bound_before_snapshotting(self):
        # Float elements would refuse float-refused if snapshotted first;
        # the total bound must refuse first, by length alone.
        over = [[0.5] * 10001]
        with self.assertRaises(RefusalError) as caught:
            meet_partitions(over, over)
        self.assertEqual(caught.exception.code, "carrier-too-large")
        many_blocks = [[i] for i in range(10001)]
        with self.assertRaises(RefusalError) as caught:
            partition_refines(many_blocks, many_blocks)
        self.assertEqual(caught.exception.code, "carrier-too-large")
        with self.assertRaises(RefusalError) as caught:
            meet_partitions([[0.5]], [[0.5]])
        self.assertEqual(caught.exception.code, "float-refused")

    def test_checked_obstruction_evaluates_only_witnesses(self):
        carrier = ["a", "b", "c"]
        calls = []

        def report(x):
            calls.append(("report", x))
            if x == "c":
                raise RuntimeError("non-witness explosion")
            return 0

        def demand(x):
            calls.append(("demand", x))
            if x == "c":
                raise RuntimeError("non-witness explosion")
            return {"a": 1, "b": 2}[x]

        checked = make_checked_obstruction(
            carrier, report, demand, left="a", right="b")
        self.assertTrue(checked.checked)
        self.assertEqual({x for _, x in calls}, {"a", "b"})
        # Inadmissible sequence values at non-witnesses are not read.
        checked = make_checked_obstruction(
            carrier, [0, 0, 0.5], [1, 2, HUGE], left="a", right="b")
        self.assertEqual((checked.demand_left, checked.demand_right), (1, 2))
        # Raising / inadmissible at a witness still refuses stably.
        with self.assertRaises(RefusalError) as caught:
            make_checked_obstruction(
                carrier, report, lambda x: 1 / 0, left="a", right="b")
        self.assertEqual(caught.exception.code, "demand-evaluation-failed")
        with self.assertRaises(RefusalError) as caught:
            make_checked_obstruction(
                carrier, [HUGE, HUGE, 0], [1, 2, 3], left="a", right="b")
        self.assertEqual(caught.exception.code, "value-too-large")
        # Sequence alignment is still required.
        with self.assertRaises(RefusalError) as caught:
            make_checked_obstruction(
                carrier, [0, 0], [1, 2, 3], left="a", right="b")
        self.assertEqual(caught.exception.code, "values-length-mismatch")


if __name__ == "__main__":
    unittest.main()


class FinalCorrectivePassTests(unittest.TestCase):
    """PR #1503 second review: immutability, exact equality, boundary."""

    def test_attribute_reassignment_refused_everywhere(self):
        from dataclasses import FrozenInstanceError
        sig = StructuralLawSignature(law="l", relation=None,
                                     direction="forward")
        fp = LawFingerprint(law="l", relation=None, direction="forward",
                            subject=ident([P("A")], [P("B")]))
        obs = make_obstruction(report_left=1, report_right=1, demand_left=1,
                               demand_right=2, demand_class="d", scope="s")
        chk = make_checked_obstruction(["a", "b"], [1, 1], [1, 2],
                                       left="a", right="b")
        dec = Decoder([(1, 2)])
        tr = complete_transport()
        cases = [(sig, "_law", "x"), (fp, "_subject", fp.subject),
                 (obs, "_demand_right", ("int", 1)),
                 (chk, "_demand_right", ("int", 1)),
                 (dec, "_entries", {}), (tr, "_relation", ("str", "x"))]
        for obj, attr, value in cases:
            with self.subTest(type=type(obj).__name__):
                before = hash(obj) if not isinstance(
                    obj, (TransportRecord, Decoder)) else None
                with self.assertRaises(FrozenInstanceError):
                    setattr(obj, attr, value)
                with self.assertRaises(FrozenInstanceError):
                    delattr(obj, attr)
                if before is not None:
                    self.assertEqual(hash(obj), before)
                    self.assertIn(obj, {obj})
        with self.assertRaises(TypeError):
            dec._entries[("int", 9)] = ("int", 9)
        self.assertEqual(dec.decode(1), 2)
        # Nested: FactorsResult pair interior mutation cannot move it.
        result = factors_finite([["a"], ["b"]], [1, 1], [1, 2])
        pair = result.obstruction_pair
        pair[0].append("mutated")
        self.assertEqual(result.obstruction_pair, (["a"], ["b"]))

    def test_mocked_digest_collision_not_equal_not_candidate(self):
        from unittest import mock
        from aleph_ir.domain import transport_identity as module
        from aleph_ir.domain import transport_record as record_module
        s1 = StructuralLawSignature(law="a", relation=None,
                                    direction="forward")
        s2 = StructuralLawSignature(law="b", relation=None,
                                    direction="forward")
        f1 = LawFingerprint(law="a", relation=None, direction="forward",
                            subject=ident([P("A")], [P("B")]))
        f2 = LawFingerprint(law="b", relation=None, direction="forward",
                            subject=ident([P("A")], [P("B")]))
        o1 = make_obstruction(report_left=1, report_right=1, demand_left=1,
                              demand_right=2, demand_class="d", scope="s")
        o2 = make_obstruction(report_left=1, report_right=1, demand_left=1,
                              demand_right=3, demand_class="d", scope="s")
        t1, t2 = complete_transport(), complete_transport(adapter_cost=9)
        with mock.patch.object(module, "_digest_canonical",
                               return_value="0" * 64), \
                mock.patch.object(record_module, "_digest_canonical",
                                  return_value="0" * 64):
            self.assertEqual(s1.signature(), s2.signature())  # index clash
            self.assertNotEqual(s1, s2)
            self.assertEqual(s1.match_status(s2), "no-candidate")
            self.assertNotEqual(f1, f2)
            self.assertEqual(law_candidate_match(f1, f2), "no-candidate")
            self.assertNotEqual(o1, o2)
            self.assertNotEqual(t1, t2)
            self.assertEqual(len({s1, s2}), 2)

    def test_stable_with_preserves_module_name_boundary(self):
        left = ident([P("X")], [P("Y"), P("Z")], "k")
        right = ident([P("X"), P("Y")], [P("Z")], "k")
        self.assertNotEqual(left.identity_key(), right.identity_key())
        self.assertTrue(display_collision(left, right))
        self.assertFalse(left.stable_with(right))
        # The weaker flattened predicate says so under its own name.
        self.assertTrue(left.flattened_stable_with(right))
        self.assertTrue(left.stable_with(left))
        # Quoted vs unquoted: identity differs; stability is weaker.
        quoted = ident([P("X")], [Q("Y")], "k")
        plain = ident([P("X")], [P("Y")], "k")
        self.assertNotEqual(quoted.identity_key(), plain.identity_key())
        self.assertNotEqual(quoted, plain)
        # Missing vs recorded exact key.
        self.assertFalse(plain.stable_with(ident([P("X")], [P("Y")], None)))
        # Equal structural signature, unequal declaration identity.
        f1 = LawFingerprint(law="l", relation=None, direction="forward",
                            subject=left)
        f2 = LawFingerprint(law="l", relation=None, direction="forward",
                            subject=right)
        self.assertEqual(law_candidate_match(f1, f2), "candidate")
        self.assertNotEqual(f1, f2)
        self.assertFalse(f1.same_declaration(f2))

    def test_repair_datum_is_partial_separator(self):
        pairs = [
            (ident([P("X")], [P("Y"), P("Z")], "k"),
             ident([P("X"), P("Y")], [P("Z")], "k")),          # split
            (ident([], [Q("A"), P("B")]), ident([], [P("A"), P("B")])),
            (ident([P("M")], [P("f")], "k"),
             ident([P("M")], [P("f")], None)),                 # exact key
            (ident([], [Q("A.B"), P("C"), P("D")]),
             ident([], [P("A"), Q("B.C"), P("D")])),           # parent
        ]
        for left, right in pairs:
            with self.subTest(left=left.flatten()):
                self.assertEqual(left.repair_datum(), right.repair_datum())
                self.assertNotEqual(left.identity_key(),
                                    right.identity_key())

    def test_assembled_admissible_fields_stay_addressable(self):
        deep = 1
        for _ in range(100):
            deep = [deep]
        record = complete_transport(adapter_tree=deep)
        self.assertTrue(record.shape_complete)
        self.assertEqual(record.content_key(),
                         complete_transport(adapter_tree=deep).content_key())
        self.assertEqual(record, complete_transport(adapter_tree=deep))
        # Joint admits exactly what kernel admits at the depth bound.
        self.assertEqual(joint_pattern(["a"], [deep], [0]),
                         kernel_pattern(["a"], [deep]))
        big = list(range(60000))
        obs = make_obstruction(report_left=big, report_right=big,
                               demand_left=big, demand_right=[],
                               demand_class="d", scope="s")
        self.assertEqual(obs, obs)
        self.assertEqual(hash(obs), hash(obs))
        self.assertEqual(len(obs.content_key()), 64)

    def test_duplicate_canonical_dict_key_refused(self):
        class Weird(str):
            def __hash__(self):
                return id(self) % 1000003

        weird = {Weird("a"): 1, Weird("a"): 2}
        self.assertEqual(len(weird), 2)
        with self.assertRaises(RefusalError) as caught:
            canonicalize(weird)
        self.assertEqual(caught.exception.code, "duplicate-canonical-key")
        # Refusal precedence is content-determined, not insertion order.
        cyclic = []
        cyclic.append(cyclic)
        for value in ({"a": 0.5, "b": cyclic}, {"b": cyclic, "a": 0.5}):
            with self.assertRaises(RefusalError) as caught:
                canonicalize(value)
            self.assertEqual(caught.exception.code, "float-refused")

    def test_zero_declared_vs_undeclared_cost(self):
        undeclared = complete_transport(adapter_cost=None)
        self.assertIn("undeclared-cost:adapter_cost",
                      undeclared.refusals())
        self.assertFalse(undeclared.shape_complete)
        declared_zero = complete_transport(adapter_cost=0)
        self.assertNotIn("undeclared-cost:adapter_cost",
                         declared_zero.refusals())
        self.assertNotEqual(undeclared.content_key(),
                            declared_zero.content_key())
        with self.assertRaises(RefusalError) as caught:
            declared_cost_vector(complete_transport())
        self.assertEqual(caught.exception.code,
                         "undeclared-cost:generator_cost")

    def test_checked_route_binds_no_maps_to_transport(self):
        # Checked explains supplied maps only; link is asserted label.
        record = complete_transport()
        checked = route_failed_transport(
            record, demand_class="anything", scope="anywhere",
            mode="checked", carrier=["a", "b"], report=[1, 1],
            demand=[1, 2], left="a", right="b")
        self.assertEqual(checked.status, "checked-finite")
        self.assertEqual(checked.transport_content_key,
                         record.content_key())
        self.assertFalse(hasattr(checked, "src"))
        self.assertFalse(hasattr(checked, "report_map"))
