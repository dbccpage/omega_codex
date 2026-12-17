"""Tests for aleph_ir.transport_ir.  AuthorityEffect: None.

Run from the package root (the directory holding ``aleph_ir/``):
``python3 -m unittest tests.test_transport_ir`` or
``python3 -m unittest discover -s tests``.  Requires the existing
``aleph_ir/component_boundary.py`` beside ``transport_ir.py``; this slice
deliberately does not duplicate it.
"""
from __future__ import annotations

import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir.component_boundary import Component, witness_paths  # noqa: E402
from aleph_ir.transport_ir import (  # noqa: E402
    CostVector,
    DeclIdentity,
    LawFingerprint,
    ObstructionRecord,
    RefusalError,
    TransportRecord,
    canonicalize,
    collection_ratio,
    cost_vector,
    display_collision,
    factors_finite,
    find_display_collisions,
    identity_from_display,
    joint_pattern,
    kernel_pattern,
    law_candidate_match,
    make_obstruction,
    meet_partitions,
    ratio_exact,
    route_failed_transport,
)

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
        replay_passed=True,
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

    def test_repair_datum_separates_collision(self):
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
        self.assertEqual(left.match_status(right), "candidate")
        self.assertNotIn("verified", LawFingerprint.match_status_vocabulary)

    def test_restriction_order_and_dict_order_do_not_move_fingerprint(self):
        left = self.fingerprint()
        right = self.fingerprint(
            restrictions=("x-nonneg", "y-nonneg"),
            substitution_signature={"y": [1, 2], "x": 0})
        self.assertEqual(law_candidate_match(left, right), "candidate")

    def test_seam_difference_is_no_candidate(self):
        left = self.fingerprint()
        right = self.fingerprint(
            subject=ident([], [P("Aleph"), Q("add")], "add-key"))
        # Same display "Aleph.add", different seams: no candidate.
        self.assertEqual(law_candidate_match(left, right), "no-candidate")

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


class TransportRecordTests(unittest.TestCase):
    def test_complete_record_verified_and_content_key_stable(self):
        record = complete_transport()
        self.assertTrue(record.verified)
        self.assertIsNone(record.refusal())
        self.assertEqual(record.completeness()["status"], "verified")
        self.assertEqual(record.content_key(),
                         complete_transport().content_key())
        self.assertNotEqual(
            record.content_key(),
            complete_transport(residuals=("leftover",)).content_key())

    def test_missing_adapter_refused(self):
        record = complete_transport(adapter_tree=None)
        self.assertIn("missing-adapter", record.refusals())
        self.assertFalse(record.verified)

    def test_identity_transport_only_without_adapter(self):
        same = ident([P("M")], [P("f")], "k")
        identity = complete_transport(src=same, dst=same, adapter_tree=None)
        self.assertTrue(identity.verified)
        loop = complete_transport(src=same, dst=same)
        self.assertIn("identity-with-adapter", loop.refusals())

    def test_identity_adapter_for_distinct_endpoints_refused(self):
        record = complete_transport(adapter_tree=["identity"])
        self.assertIn("identity-adapter-for-distinct-endpoints",
                      record.refusals())

    def test_partial_environment_refused(self):
        for kind in ("partial-replay-fingerprint", None, "full", ""):
            record = complete_transport(environment_kind=kind)
            self.assertIn("environment-not-full-manifest", record.refusals())

    def test_sorry_axiom_refused(self):
        record = complete_transport(axioms=("propext", "sorryAx"))
        self.assertIn("sorry-axiom", record.refusals())
        record = complete_transport(axioms=("Lean.sorryAx",))
        self.assertIn("sorry-axiom", record.refusals())

    def test_undischarged_and_extra_obligations_refused(self):
        record = complete_transport(discharged=())
        self.assertIn("undischarged-obligations", record.refusals())
        record = complete_transport(discharged=("obligation-1", "invented"))
        self.assertIn("discharged-not-obligated", record.refusals())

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
            self.assertFalse(record.verified)

    def test_relation_direction_replay_toolchain_refused(self):
        self.assertIn("invalid-relation",
                      complete_transport(relation="similar").refusals())
        self.assertIn("invalid-direction",
                      complete_transport(direction="sideways").refusals())
        self.assertIn("replay-not-passed",
                      complete_transport(replay_passed=False).refusals())
        self.assertIn("replay-not-passed",
                      complete_transport(replay_passed=1).refusals())
        self.assertIn("missing-toolchain",
                      complete_transport(toolchain=None).refusals())

    def test_all_relations_and_directions_accepted(self):
        for relation in ("transport", "equivalence", "definitional-equality",
                         "logical-equivalence", "refinement"):
            for direction in ("forward", "backward", "bidirectional"):
                record = complete_transport(relation=relation,
                                            direction=direction)
                self.assertTrue(record.verified, (relation, direction))

    def test_bad_context_refused(self):
        duplicate = complete_transport(
            context=(("x", ["const", "Nat"]), ("x", ["const", "Int"])))
        self.assertIn("invalid-context", duplicate.refusals())
        malformed = complete_transport(context=(("x",),))
        self.assertIn("invalid-context", malformed.refusals())


class ObstructionTests(unittest.TestCase):
    def test_valid_obstruction_and_content_key(self):
        record = make_obstruction(
            report_left="A.B.C", report_right="A.B.C",
            demand_left=["A", "B", "C"], demand_right=["A", "B.C"],
            demand_class="component-boundaries", scope="witness-paths",
            left="abc", right="aQuoted", carrier=["abc", "aQuoted"])
        self.assertIsInstance(record, ObstructionRecord)
        self.assertEqual(len(record.content_key()), 64)

    def test_reports_differ_refused(self):
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="x", report_right="y",
                             demand_left=1, demand_right=2,
                             demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "reports-differ")

    def test_demands_equal_refused(self):
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="x", report_right="x",
                             demand_left=1, demand_right=1,
                             demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "demands-equal")

    def test_empty_carrier_no_witness(self):
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="x", report_right="x",
                             demand_left=1, demand_right=2,
                             demand_class="d", scope="s", carrier=[])
        self.assertEqual(caught.exception.code, "empty-carrier")

    def test_witness_not_in_carrier_refused(self):
        with self.assertRaises(RefusalError) as caught:
            make_obstruction(report_left="x", report_right="x",
                             demand_left=1, demand_right=2,
                             demand_class="d", scope="s",
                             left="ghost", carrier=["a", "b"])
        self.assertEqual(caught.exception.code, "witness-not-in-carrier")

    def test_route_failed_transport_links_content_key(self):
        failed = complete_transport(residuals=None)
        obstruction = route_failed_transport(
            failed, report_left="r", report_right="r",
            demand_left=1, demand_right=2,
            demand_class="residual", scope="finite")
        self.assertEqual(obstruction.transport_content_key,
                         failed.content_key())

    def test_route_complete_transport_refused(self):
        with self.assertRaises(RefusalError) as caught:
            route_failed_transport(
                complete_transport(), report_left="r", report_right="r",
                demand_left=1, demand_right=2,
                demand_class="d", scope="s")
        self.assertEqual(caught.exception.code, "transport-not-failed")


class FiniteKernelTests(unittest.TestCase):
    def test_kernel_pattern_partition(self):
        carrier = ["a", "b", "c", "d"]
        self.assertEqual(kernel_pattern(carrier, [0, 1, 0, 0]),
                         (("a", "c", "d"), ("b",)))
        self.assertEqual(kernel_pattern(carrier, lambda x: x in "ab"),
                         (("a", "b"), ("c", "d")))
        self.assertEqual(kernel_pattern([], []), ())

    def test_joint_pattern_is_least_repair(self):
        carrier = ["a", "b", "c", "d"]
        report = [0, 0, 1, 1]
        demand = [0, 1, 0, 1]
        joint = joint_pattern(carrier, report, demand)
        self.assertEqual(joint, (("a",), ("b",), ("c",), ("d",)))
        # Least: joint refines each kernel, and equals their meet; it does
        # not split beyond the pair (here report alone merges a/b, demand
        # alone merges a/c, joint separates exactly those).
        self.assertEqual(
            joint,
            meet_partitions(kernel_pattern(carrier, report),
                            kernel_pattern(carrier, demand)))
        coarser = joint_pattern(carrier, report, [0, 0, 0, 0])
        self.assertEqual(coarser, kernel_pattern(carrier, report))

    def test_meet_partitions_refuses_mismatched_carriers(self):
        with self.assertRaises(RefusalError):
            meet_partitions((("a",), ("b",)), (("a",), ("c",)))
        with self.assertRaises(RefusalError):
            meet_partitions((("a", "a"),), (("a",),))

    def test_factors_with_decoder(self):
        result = factors_finite(["a", "b", "c"], [0, 1, 0],
                                ["even", "odd", "even"])
        self.assertTrue(result)
        self.assertTrue(result.factors)
        self.assertEqual(result.decoder, {0: "even", 1: "odd"})
        self.assertIsNone(result.obstruction_pair)

    def test_factors_obstruction_pair(self):
        result = factors_finite(["a", "b", "c"], [0, 0, 1],
                                ["x", "y", "x"], demand_class="label")
        self.assertFalse(result)
        self.assertIsNone(result.decoder)
        self.assertEqual(result.obstruction_pair, ("a", "b"))
        self.assertEqual(result.obstruction.demand_class, "label")
        self.assertEqual(result.obstruction.left, "a")

    def test_factors_empty_carrier_refused(self):
        with self.assertRaises(RefusalError) as caught:
            factors_finite([], [], [])
        self.assertEqual(caught.exception.code, "empty-carrier")

    def test_carrier_bound_and_duplicates_refused(self):
        with self.assertRaises(RefusalError) as caught:
            kernel_pattern(list(range(10001)), [0] * 10001)
        self.assertEqual(caught.exception.code, "carrier-too-large")
        with self.assertRaises(RefusalError) as caught:
            kernel_pattern(["a", "a"], [0, 1])
        self.assertEqual(caught.exception.code, "duplicate-carrier-element")
        with self.assertRaises(RefusalError):
            kernel_pattern(["a", "b"], [0])

    def test_float_report_value_refused(self):
        with self.assertRaises(RefusalError):
            kernel_pattern(["a"], [0.5])


class CostTests(unittest.TestCase):
    def test_cost_vector_stays_a_vector(self):
        vector = cost_vector(complete_transport(), generator_cost=7,
                             substitution_cost=11)
        self.assertEqual(vector, CostVector(3, 2, 5, 7, 11))
        self.assertEqual(vector.as_tuple(), (3, 2, 5, 7, 11))
        self.assertFalse(hasattr(vector, "total"))

    def test_exact_ratio_reduced(self):
        record = complete_transport()  # 3 + 2 + 5, plus 7 + 11 = 28
        ratio = collection_ratio(record, 8, generator_cost=7,
                                 substitution_cost=11)
        self.assertEqual(ratio, Fraction(7, 2))
        self.assertEqual(ratio_exact(record, 8, generator_cost=7,
                                     substitution_cost=11), [7, 2])

    def test_ratio_refuses_incomplete_transport(self):
        with self.assertRaises(RefusalError) as caught:
            collection_ratio(complete_transport(residuals=None), 8)
        self.assertEqual(caught.exception.code, "incomplete-transport")
        with self.assertRaises(RefusalError):
            cost_vector(complete_transport(axioms=("sorryAx",)))

    def test_ratio_refuses_zero_bool_and_float_denominator(self):
        for bad in (0, -3, True, 2.0):
            with self.assertRaises(RefusalError) as caught:
                collection_ratio(complete_transport(), bad)
            self.assertEqual(caught.exception.code, "invalid-denominator")

    def test_cost_vector_refuses_bool_cost(self):
        with self.assertRaises(RefusalError):
            CostVector(adapter=True, residual=0, certificate=0,
                       generator=0, substitution=0)
        with self.assertRaises(RefusalError):
            cost_vector(complete_transport(), generator_cost=-1)


class CanonicalizeTests(unittest.TestCase):
    def test_canonicalize_exact_data_only(self):
        self.assertEqual(canonicalize({"b": (1, 2), "a": Fraction(3, 4)}),
                         {"a": ["fraction", 3, 4], "b": [1, 2]})
        # Bool and int canonicalize to distinct JSON (true vs 1).
        from aleph_ir.transport_ir import canonical_json
        self.assertNotEqual(canonical_json(True), canonical_json(1))
        with self.assertRaises(RefusalError):
            canonicalize({1: "non-string key"})
        with self.assertRaises(RefusalError):
            canonicalize({"x"})


if __name__ == "__main__":
    unittest.main()
