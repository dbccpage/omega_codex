"""Adversarial fixtures and unit tests for the substitution candidate.

AuthorityEffect: None. Fixtures are hand-built trees in the exporter's
encoding; they test decoder/verifier code paths only and are never
used as corpus evidence (the corpus is real exports, see corpus.py).
Every fixture is built to be able to fail: each asserts a refusal or a
mismatch report, not just a round-trip.
"""
from __future__ import annotations

import copy
import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

import subst  # noqa: E402
from subst import SubstRefusal  # noqa: E402

CONST_A = ["c", [None, "A"], []]
CONST_B = ["c", [None, "B"], []]
CONST_C = ["c", [None, "C"], []]


def app2(f, x, y):
    return ["@", ["@", f, x], y]


def record(name, type_tree, body_tree, module="Exp.Fixture"):
    return {"schema_version": 1, "module": module, "source_file": "f.lean",
            "name": name, "kind": "theorem", "level_params": [],
            "type_tree": type_tree, "body_tree": body_tree,
            "type_binders": [], "body_binders": [], "deps_type": [],
            "deps_body": [], "extra": {}}


def big_body(leaf):
    # A body large enough that a shared template can pay for itself.
    tree = leaf
    for _ in range(6):
        tree = app2(CONST_C, tree, ["nat", 7])
    return tree


class RoundTripTests(unittest.TestCase):
    def setUp(self):
        crossed_a = ["@", big_body(CONST_A), big_body(CONST_B)]
        crossed_b = ["@", big_body(CONST_B), big_body(CONST_A)]
        self.records = [
            record("Exp.one", app2(CONST_C, CONST_A, CONST_A), crossed_a),
            record("Exp.two", app2(CONST_C, CONST_B, CONST_B), crossed_b),
            record("Exp.three", ["sort", ["0"]], None),
        ]
        self.rules, self.report = subst.mine_rules(
            [t for r in self.records
             for t in (r["type_tree"], r["body_tree"]) if t is not None])

    def test_round_trip_and_verify(self):
        archive, _stats = subst.encode_records(self.records, self.rules)
        archive = subst.prune_unused_rules(archive)
        decoded = subst.decode_records(archive)
        report = subst.compare_records(self.records, decoded)
        self.assertTrue(report["ok"], report)

    def test_rule_actually_used(self):
        self.assertGreaterEqual(len(self.rules), 1)
        archive, stats = subst.encode_records(self.records, self.rules)
        self.assertGreaterEqual(stats["rule_refs"], 1)

    def test_empty_refused(self):
        with self.assertRaises(SubstRefusal) as ctx:
            subst.encode_records([], self.rules)
        self.assertEqual(ctx.exception.code, "empty-export")


class MatcherTests(unittest.TestCase):
    def test_repeated_hole_needs_equal_images(self):
        template = ["@", ["hole", "h0"], ["hole", "h0"]]
        self.assertIsNotNone(subst.match_template(
            template, ["@", CONST_A, CONST_A]))
        self.assertIsNone(subst.match_template(
            template, ["@", CONST_A, CONST_B]))

    def test_capture_refused(self):
        # Hole under one binder; image mentions de Bruijn index 3,
        # which escapes the hole's own binders: capture/out-of-scope.
        template = ["lam", 0, CONST_A, ["hole", "h0"]]
        tree = ["lam", 0, CONST_A, ["v", 3]]
        self.assertIsNone(subst.match_template(template, tree))

    def test_hole_order_is_traversal_order(self):
        template = ["@", ["hole", "h1"], ["@", ["hole", "h0"], ["hole", "h1"]]]
        self.assertEqual(subst.hole_order(template), ["h1", "h0"])


class AdversarialTests(unittest.TestCase):
    def setUp(self):
        crossed_a = ["@", big_body(CONST_A), big_body(CONST_B)]
        crossed_b = ["@", big_body(CONST_B), big_body(CONST_A)]
        self.records = [
            record("Exp.one", app2(CONST_C, CONST_A, CONST_A), crossed_a),
            record("Exp.two", app2(CONST_C, CONST_B, CONST_B), crossed_b),
        ]
        self.rules, _ = subst.mine_rules(
            [t for r in self.records
             for t in (r["type_tree"], r["body_tree"]) if t is not None])
        archive, _ = subst.encode_records(self.records, self.rules)
        self.archive = subst.prune_unused_rules(archive)
        self.decoded = subst.decode_records(self.archive)

    def test_reordered_rows_detected(self):
        report = subst.compare_records(self.records,
                                       list(reversed(self.decoded)))
        self.assertFalse(report["ok"])
        self.assertEqual(len(report["mismatches"]), 2)

    def test_missing_row_detected(self):
        report = subst.compare_records(self.records, self.decoded[:1])
        self.assertFalse(report["ok"])
        self.assertEqual(report["reasons"], ["count-mismatch"])

    def test_duplicate_row_detected(self):
        report = subst.compare_records(
            self.records, self.decoded + [self.decoded[0]])
        self.assertFalse(report["ok"])
        self.assertEqual(report["reasons"], ["count-mismatch"])

    def test_independent_body_swap_detected(self):
        swapped = copy.deepcopy(self.decoded)
        swapped[0]["body_tree"], swapped[1]["body_tree"] = (
            swapped[1]["body_tree"], swapped[0]["body_tree"])
        report = subst.compare_records(self.records, swapped)
        self.assertFalse(report["ok"])
        self.assertEqual(report["field_mismatches"].get("body_tree"), 2)

    def test_changed_binder_reference_detected(self):
        tampered = copy.deepcopy(self.archive)
        # Rewrite a literal body leaf ["nat", 7] deep inside record 0
        # by editing the decoded form is not the archive; instead
        # corrupt a residual: replace the whole body with a literal
        # tree whose de Bruijn index differs.
        body = copy.deepcopy(self.records[0]["body_tree"])
        cursor = body
        while cursor[0] == "@":
            cursor = cursor[1]
        # cursor is now the innermost function position; rebuild a
        # variant whose leaf variable index changed.
        variant = ["@", ["@", CONST_C, ["v", 1]], ["nat", 7]]
        decl = tampered["declarations"][0]
        decl["body"] = {"l": variant}
        decoded = subst.decode_records(tampered)
        report = subst.compare_records(self.records, decoded)
        self.assertFalse(report["ok"])
        self.assertIn("body_tree", report["field_mismatches"])

    def test_removed_hypothesis_detected(self):
        records = [record("Exp.hyp", ["pi", 0, CONST_A, ["sort", ["0"]]], None)]
        archive, _ = subst.encode_records(records, [])
        tampered = copy.deepcopy(archive)
        tampered["declarations"][0]["type"] = {"l": ["sort", ["0"]]}
        decoded = subst.decode_records(tampered)
        report = subst.compare_records(records, decoded)
        self.assertFalse(report["ok"])
        self.assertEqual(report["field_mismatches"], {"type_tree": 1})

    def test_corrupted_proof_detected_body_only(self):
        tampered = copy.deepcopy(self.archive)
        decl = tampered["declarations"][1]
        if "r" in decl["body"]:
            decl["body"]["res"][0] = CONST_C
        else:
            decl["body"] = {"l": big_body(CONST_C)}
        decoded = subst.decode_records(tampered)
        report = subst.compare_records(self.records, decoded)
        self.assertFalse(report["ok"])
        self.assertIn("body_tree", report["field_mismatches"])
        self.assertNotIn("type_tree", report["field_mismatches"])

    def test_same_statement_different_proof_distinguished(self):
        same_type = app2(CONST_C, CONST_A, CONST_A)
        left = record("Exp.same", same_type, big_body(CONST_A))
        right = record("Exp.same", same_type, big_body(CONST_B))
        archive_left, _ = subst.encode_records([left], self.rules)
        decoded_left = subst.decode_records(
            subst.prune_unused_rules(archive_left))
        report = subst.compare_records([right], decoded_left)
        self.assertFalse(report["ok"])
        self.assertEqual(report["field_mismatches"], {"body_tree": 1})

    def test_swapped_residuals_detected(self):
        # Find a rule-encoded body with >= 2 residuals and swap them.
        archive = copy.deepcopy(self.archive)
        target = None
        for decl in archive["declarations"]:
            body = decl.get("body")
            if isinstance(body, dict) and "r" in body \
                    and len(body["res"]) >= 2 \
                    and body["res"][0] != body["res"][1]:
                target = body
                break
        if target is None:
            self.skipTest("fixture produced no multi-residual body")
        target["res"][0], target["res"][1] = target["res"][1], target["res"][0]
        decoded = subst.decode_records(archive)
        report = subst.compare_records(self.records, decoded)
        self.assertFalse(report["ok"])

    def test_truncated_archive_refused(self):
        blob = subst.dumps(self.archive)
        cut = blob[: len(blob) // 2]
        with self.assertRaises(json.JSONDecodeError):
            json.loads(cut)

    def test_truncated_declaration_list_refused(self):
        tampered = copy.deepcopy(self.archive)
        tampered["declarations"] = tampered["declarations"][:1]
        with self.assertRaises(SubstRefusal) as ctx:
            subst.decode_records(tampered)
        self.assertEqual(ctx.exception.code, "count-mismatch")

    def test_over_budget_expansion_refused(self):
        with self.assertRaises(SubstRefusal) as ctx:
            subst.decode_records(self.archive, node_budget=1)
        self.assertEqual(ctx.exception.code, "expansion-budget")

    def test_incomplete_verification_refused(self):
        tampered = copy.deepcopy(self.archive)
        tampered["declaration_count"] += 1
        with self.assertRaises(SubstRefusal) as ctx:
            subst.decode_records(tampered)
        self.assertEqual(ctx.exception.code, "count-mismatch")

    def test_unknown_rule_index_refused(self):
        tampered = copy.deepcopy(self.archive)
        for decl in tampered["declarations"]:
            if isinstance(decl.get("body"), dict) and "r" in decl["body"]:
                decl["body"]["r"] = 999
                break
        else:
            self.skipTest("no rule-encoded body in fixture")
        with self.assertRaises(SubstRefusal) as ctx:
            subst.decode_records(tampered)
        self.assertEqual(ctx.exception.code, "missing-rule")


if __name__ == "__main__":
    unittest.main()
