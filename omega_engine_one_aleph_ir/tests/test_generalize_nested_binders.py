"""Nested-binder regressions for aleph_ir.generalize.

Pins: hole reuse keyed by binder/projection context (the same ordered
mismatch in incompatible contexts is not one conflated hole), let
value/body and shadowing depths, capture vs escaping de Bruijn
indices, projection metadata, deterministic hole allocation, and
malformed/out-of-scope input refusing instead of claiming a
successful reconstruction. Ordinary Plotkin-style reuse within one
context and the stricter bijective_holes=True guard are preserved.
AuthorityEffect: None.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir import generalize  # noqa: E402
from aleph_ir.generalize import (anti_unify, substitute,  # noqa: E402
                                 supplied_generator_control)


def C(name):
    return ["c", [None, name], []]


def app(head, *args):
    for arg in args:
        head = ["@", head, arg]
    return head


def pi(dom, body, kind=0):
    return ["pi", kind, dom, body]


def lam(dom, body, kind=0):
    return ["lam", kind, dom, body]


def let(dom, val, body, nondep=False):
    return ["let", nondep, dom, val, body]


def v(i):
    return ["v", i]


NAT, INT = C("Nat"), C("Int")


class GeneralizeCase(unittest.TestCase):
    def assertProposed(self, left, right, holes=None, **kwargs):
        got = anti_unify(left, right, **kwargs)
        self.assertEqual(got["status"], "proposed", got)
        self.assertTrue(got["reconstructs"])
        self.assertFalse(got["certified"])
        self.assertFalse(got["proof_generalization"])
        if holes is not None:
            self.assertEqual(len(got["holes"]), holes, got)
        self.assertEqual(
            substitute(got["template"], got["substitutions"][0]), left)
        self.assertEqual(
            substitute(got["template"], got["substitutions"][1]), right)
        return got

    def assertRefused(self, left, right, refusal, **kwargs):
        got = anti_unify(left, right, **kwargs)
        self.assertEqual(got["status"], "refused", got)
        self.assertEqual(got["refusal"], refusal, got)
        self.assertFalse(got["reconstructs"])
        self.assertIsNone(got["template"])
        self.assertIsNone(got["substitutions"])
        return got


class TestContextKeyedHoleReuse(GeneralizeCase):
    def test_same_pair_at_different_depths_gets_distinct_holes(self):
        # (a, b) at depth 0 and again under a binder: two holes, each
        # with its own type obligation, not one conflated hole.
        got = self.assertProposed(
            app(C("f"), C("a"), lam(NAT, C("a"))),
            app(C("f"), C("b"), lam(NAT, C("b"))), holes=2)
        self.assertEqual([h["name"] for h in got["holes"]], ["h0", "h1"])

    def test_same_pair_under_different_binder_domains(self):
        self.assertProposed(
            app(C("f"), lam(NAT, C("a")), lam(INT, C("a"))),
            app(C("f"), lam(NAT, C("b")), lam(INT, C("b"))), holes=2)
        # pi domain position vs pi body position.
        self.assertProposed(pi(C("a"), C("a")), pi(C("b"), C("b")), holes=2)
        # Shadowed telescopes in opposite order are different contexts.
        self.assertProposed(
            app(C("f"), lam(NAT, lam(INT, C("a"))),
                lam(INT, lam(NAT, C("a")))),
            app(C("f"), lam(NAT, lam(INT, C("b"))),
                lam(INT, lam(NAT, C("b")))), holes=2)

    def test_same_pair_in_identical_contexts_still_reuses_one_hole(self):
        self.assertProposed(
            app(C("f"), lam(NAT, C("a")), lam(NAT, C("a"))),
            app(C("f"), lam(NAT, C("b")), lam(NAT, C("b"))), holes=1)
        # Application position alone does not split a hole.
        self.assertProposed(
            app(C("f"), C("a"), C("a")), app(C("f"), C("b"), C("b")),
            holes=1)

    def test_ordinary_vs_bijective_holes_preserved(self):
        left = app(C("f"), C("a"), C("a"))
        right = app(C("f"), C("b"), C("c"))
        self.assertProposed(left, right, holes=2)
        self.assertRefused(left, right, "inconsistent-substitution",
                           bijective_holes=True)
        self.assertRefused(right, left, "inconsistent-substitution",
                           bijective_holes=True)
        # The bijective guard is global, even across binder contexts.
        self.assertRefused(
            app(C("f"), C("a"), lam(NAT, C("a"))),
            app(C("f"), C("b"), lam(NAT, C("c"))),
            "inconsistent-substitution", bijective_holes=True)


class TestLetAndShadowing(GeneralizeCase):
    def test_let_value_vs_body_are_distinct_contexts(self):
        self.assertProposed(
            let(NAT, C("a"), app(C("f"), C("a"))),
            let(NAT, C("b"), app(C("f"), C("b"))), holes=2)
        # Domain, value, and body positions are three contexts.
        self.assertProposed(
            let(C("a"), C("a"), C("a")), let(C("b"), C("b"), C("b")),
            holes=3)

    def test_plain_let_proposed_and_body_var_kept(self):
        got = self.assertProposed(
            let(NAT, C("a"), v(0)), let(NAT, C("b"), v(0)), holes=1)
        self.assertEqual(got["template"][4], v(0))

    def test_let_capture_from_value_and_body(self):
        # Value sits outside the let binder but inside the pi binder.
        self.assertRefused(
            pi(NAT, app(C("f"), let(NAT, v(0), v(0)))),
            pi(NAT, app(C("f"), let(NAT, C("a"), v(0)))), "capture")
        # Body naming the let variable, and body naming the outer pi
        # variable past the let binder, both capture.
        self.assertRefused(
            let(NAT, C("a"), app(C("f"), v(0))),
            let(NAT, C("a"), app(C("f"), C("b"))), "capture")
        self.assertRefused(
            pi(NAT, let(NAT, C("a"), app(C("f"), v(1)))),
            pi(NAT, let(NAT, C("a"), app(C("f"), C("b")))), "capture")

    def test_shadowing_equal_vars_kept_mismatch_captures(self):
        # Inner v0 and outer v1 under two binders are both in scope.
        self.assertProposed(
            lam(NAT, lam(INT, app(C("f"), v(0), v(1)))),
            lam(NAT, lam(INT, app(C("f"), v(0), v(1)))), holes=0)
        self.assertRefused(
            lam(NAT, lam(INT, app(C("f"), v(0)))),
            lam(NAT, lam(INT, app(C("f"), v(1)))), "capture")
        self.assertRefused(
            lam(NAT, lam(INT, app(C("f"), v(1)))),
            lam(NAT, lam(INT, app(C("f"), C("a")))), "capture")

    def test_forall_domain_hole_body_var_kept(self):
        got = self.assertProposed(
            pi(NAT, app(C("f"), v(0))), pi(INT, app(C("f"), v(0))), holes=1)
        self.assertEqual(got["template"][3], app(C("f"), v(0)))
        self.assertRefused(pi(NAT, v(0)), lam(NAT, v(0)),
                           "unsupported-higher-order")
        self.assertRefused(pi(NAT, v(0), kind=0), pi(NAT, v(0), kind=1),
                           "unsupported-higher-order")


class TestProjection(GeneralizeCase):
    def test_proj_containing_generalized_expression(self):
        got = self.assertProposed(
            ["proj", [None, "S"], 0, app(C("g"), C("a"))],
            ["proj", [None, "S"], 0, app(C("g"), C("b"))], holes=1)
        self.assertEqual(got["template"][:3], ["proj", [None, "S"], 0])

    def test_proj_context_splits_hole_reuse(self):
        self.assertProposed(
            app(C("f"), ["proj", "S", 0, C("a")], C("a")),
            app(C("f"), ["proj", "S", 0, C("b")], C("b")), holes=2)
        self.assertProposed(
            app(C("f"), ["proj", "S", 0, C("a")], ["proj", "T", 1, C("a")]),
            app(C("f"), ["proj", "S", 0, C("b")], ["proj", "T", 1, C("b")]),
            holes=2)

    def test_proj_metadata_mismatch_and_capture_refuse(self):
        self.assertRefused(["proj", "S", 0, C("a")], ["proj", "S", 1, C("a")],
                           "unsupported-fragment")
        self.assertRefused(["proj", "S", 0, C("a")], ["proj", "T", 0, C("a")],
                           "unsupported-fragment")
        self.assertRefused(
            lam(NAT, ["proj", "S", 0, app(C("g"), v(0))]),
            lam(NAT, ["proj", "S", 0, app(C("g"), C("a"))]), "capture")


class TestMalformedAndOutOfScope(GeneralizeCase):
    def test_out_of_scope_never_reconstructs(self):
        cases = [
            (v(0), v(0)),
            (app(C("f"), v(0)), app(C("f"), C("a"))),
            (lam(NAT, v(1)), lam(NAT, v(1))),
            (lam(NAT, app(C("f"), v(1))), lam(NAT, app(C("f"), C("a")))),
            # Escaping past a let binder from its value position.
            (let(NAT, v(0), v(0)), let(NAT, C("a"), v(0))),
        ]
        for left, right in cases:
            with self.subTest(left=left, right=right):
                self.assertRefused(left, right, "out-of-scope")

    def test_malformed_never_reconstructs(self):
        cases = [
            (["pi", 0, NAT], ["pi", 0, NAT], "malformed-tree"),
            (["pi", 0, NAT, v(0), C("x")], ["pi", 0, INT, v(0), C("x")],
             "malformed-tree"),
            (["let", False, NAT, C("a")], ["let", False, NAT, C("b")],
             "malformed-tree"),
            (["bogus", 1], ["bogus", 1], "malformed-tree"),
            (["mvar"], ["mvar"], "unsupported-fragment"),
            (["fvar", "x"], ["fvar", "x"], "unsupported-fragment"),
            (lam(NAT, v(True)), lam(NAT, v(1)), "malformed-tree"),
            (["nat", 1.0], ["nat", 1], "malformed-tree"),
            (app(C("f"), v(-1)), app(C("f"), C("a")), "malformed-tree"),
            (["proj", "S", "0", C("a")], ["proj", "S", "0", C("b")],
             "malformed-tree"),
            (pi(NAT, v(0), kind=9), pi(INT, v(0), kind=9), "malformed-tree"),
            (let(NAT, C("a"), v(0), nondep=1),
             let(NAT, C("b"), v(0), nondep=1), "malformed-tree"),
            (["sort", ["bogus"]], ["sort", ["0"]], "malformed-tree"),
            (["sort", ["param", [None, "u"]]], ["sort", ["0"]],
             "malformed-tree"),
            (["c", [None, "a"], "x"], ["c", [None, "b"], "x"],
             "malformed-tree"),
            (["@"], ["@", C("f"), C("a")], "malformed-tree"),
            ("x", "y", "malformed-tree"),
            (["hole", "h0"], C("a"), "malformed-tree"),
            (app(C("f"), ["hole", "h0"]), app(C("f"), C("a")),
             "malformed-tree"),
            (app(C("f"), v(-2)), app(C("f"), C("a")), "malformed-tree"),
        ]
        for left, right, refusal in cases:
            with self.subTest(left=left, right=right):
                self.assertRefused(left, right, refusal)

    def test_identical_variable_head_refuses(self):
        term = lam(NAT, app(v(0), C("a")))
        self.assertRefused(term, term, "unsupported-higher-order")

    def test_deeply_nested_refuses_instead_of_crashing(self):
        left, right = C("a"), C("b")
        for _ in range(5000):
            left, right = app(C("f"), left), app(C("f"), right)
        self.assertRefused(left, right, "malformed-tree")

    def test_valid_levels_and_constants_generalize(self):
        self.assertProposed(["sort", ["u", 0]], ["sort", ["s", ["u", 0]]],
                            holes=1)
        self.assertProposed(["c", [None, "a"], [["u", 0]]],
                            ["c", [None, "a"], [["0"]]], holes=1)


class TestSuppliedGenerator(GeneralizeCase):
    def test_supplied_capture_oos_malformed_refuse(self):
        cases = [
            (lam(NAT, ["hole", "h0"]), [{"h0": v(0)}, {"h0": C("a")}],
             [lam(NAT, v(0)), lam(NAT, C("a"))], "capture"),
            (v(0), [{}, {}], [v(0), v(0)], "out-of-scope"),
            (["pi", 0], [{}, {}], [["pi", 0], ["pi", 0]], "malformed-tree"),
            (["hole", "h0"], [{}, {"h0": C("a")}], [C("a"), C("a")],
             "malformed-tree"),
        ]
        for template, thetas, originals, refusal in cases:
            with self.subTest(template=template):
                got = supplied_generator_control(template, thetas, originals)
                self.assertEqual(got["status"], "refused", got)
                self.assertEqual(got["refusal"], refusal, got)
                self.assertFalse(got["reconstructs"])
                self.assertFalse(got["discovered"])

    def test_supplied_closed_generator_accepted_with_holes_listed(self):
        template = lam(NAT, app(C("f"), ["hole", "h0"]))
        thetas = [{"h0": C("a")}, {"h0": C("b")}]
        originals = [lam(NAT, app(C("f"), C("a"))),
                     lam(NAT, app(C("f"), C("b")))]
        got = supplied_generator_control(template, thetas, originals)
        self.assertEqual(got["status"], "accepted", got)
        self.assertTrue(got["reconstructs"])
        self.assertEqual([h["name"] for h in got["holes"]], ["h0"])
        self.assertFalse(got["certified"])

    def test_substitute_does_not_rewrite_metadata(self):
        self.assertEqual(
            substitute(["c", ["hole", "h0"], []], {"h0": [None, "Nat"]}),
            ["c", ["hole", "h0"], []])
        # Hole-shaped name metadata in both inputs is a name, not a
        # pre-existing hole: it reconstructs exactly.
        self.assertProposed(["c", ["hole", "h0"], []],
                            ["c", ["hole", "h0"], []], holes=0)

    def test_substitute_malformed_raises_not_silent_hole(self):
        for template in (["@", ["hole", "h0"]],
                         ["pi", 0, NAT, ["hole", "h0"], "x"],
                         ["let", False, NAT, ["hole", "h0"]],
                         ["proj", "S", 0, ["hole", "h0"], "x"],
                         ["hole", 1], ["hole", ""], ["bogus", ["hole", "h0"]],
                         "x", []):
            with self.subTest(template=template):
                with self.assertRaises(ValueError):
                    substitute(template, {"h0": C("a"), 1: C("a"),
                                          "": C("a")})
        with self.assertRaises(KeyError):
            substitute(["hole", "nope"], {})

    def test_supplied_variable_head_via_hole_refuses(self):
        term = lam(NAT, app(v(0), C("a")))
        got = supplied_generator_control(
            ["hole", "h0"], [{"h0": term}, {"h0": term}], [term, term])
        self.assertEqual(got["status"], "refused", got)
        self.assertEqual(got["refusal"], "unsupported-higher-order")

    def test_results_do_not_alias_inputs(self):
        left, right = app(C("f"), C("a")), app(C("f"), C("b"))
        got = self.assertProposed(left, right, holes=1)
        got["template"][1][1][1] = "MUT"
        got["substitutions"][0]["h0"][1][1] = "MUT"
        self.assertEqual(left, app(C("f"), C("a")))
        theta = {"h0": C("a")}
        substitute(["hole", "h0"], theta)[1][1] = "MUT"
        self.assertEqual(theta, {"h0": C("a")})


class TestDeterminismAndWording(GeneralizeCase):
    def test_hole_allocation_is_deterministic_traversal_order(self):
        # Domain before body; let domain/value before body.
        left = pi(C("a"), let(NAT, C("c"), app(C("f"), C("e"))))
        right = pi(C("b"), let(NAT, C("d"), app(C("f"), C("g"))))
        first = self.assertProposed(left, right, holes=3)
        self.assertEqual(first, anti_unify(left, right))
        self.assertEqual(
            [first["substitutions"][0][h["name"]] for h in first["holes"]],
            [C("a"), C("c"), C("e")])

    def test_no_least_general_claim(self):
        self.assertIn("not claimed", generalize.__doc__)
        self.assertIn("least general", generalize.__doc__)
        self.assertIn("not typed elaboration", generalize.__doc__)
        got = self.assertProposed(C("a"), C("b"), holes=1)
        self.assertEqual(got["relation"], "shared statement schema")
        self.assertFalse(got["unconditional_symmetric"])


if __name__ == "__main__":
    unittest.main()
