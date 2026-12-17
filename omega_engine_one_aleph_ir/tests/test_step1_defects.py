"""Step-1 defect regressions: generalize, compression, evaluate, inventory.

Each test pins a defect that previously produced a wrong (not merely
missing) result: inconsistent-substitution refusal of a specialization,
capture through proj/let, a self-hashed certificate reaching a ratio,
binary_transport never firing in evaluate.law_roles, and phantom
imports from comments/bodies in inventory.parse_import_facts.
AuthorityEffect: None.
"""
import hashlib
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir.compression import (FULL_ENVIRONMENT_KIND, ReplayBinding,  # noqa: E402
                                 compression_account)
from aleph_ir.evaluate import law_roles  # noqa: E402
from aleph_ir.generalize import anti_unify, substitute  # noqa: E402
from aleph_ir.inventory import parse_import_facts  # noqa: E402


def _const(name):
    return ["c", [None, name], []]


def _name_tree(dotted):
    out = None
    for part in dotted.split("."):
        out = [out, part]
    return out


def _c(dotted):
    return ["c", _name_tree(dotted), []]


def _app(head, *args):
    for arg in args:
        head = ["@", head, arg]
    return head


def _pi(dom, body):
    return ["pi", 0, dom, body]


def _v(i):
    return ["v", i]


class TestAntiUnifySpecialization(unittest.TestCase):
    def test_repeated_term_specializes_by_default(self):
        # f a a vs f b c: one term, two images -- a specialization with
        # two holes, not an inconsistent substitution.
        left = _app(_const("f"), _const("a"), _const("a"))
        right = _app(_const("f"), _const("b"), _const("c"))
        got = anti_unify(left, right)
        self.assertEqual(got["status"], "proposed")
        self.assertEqual(len(got["holes"]), 2)
        self.assertTrue(got["reconstructs"])
        self.assertEqual(substitute(got["template"], got["substitutions"][0]),
                         left)
        self.assertEqual(substitute(got["template"], got["substitutions"][1]),
                         right)

    def test_bijective_holes_refuses_specialization(self):
        left = _app(_const("f"), _const("a"), _const("a"))
        right = _app(_const("f"), _const("b"), _const("c"))
        got = anti_unify(left, right, bijective_holes=True)
        self.assertEqual(got["status"], "refused")
        self.assertEqual(got["refusal"], "inconsistent-substitution")
        # The mirror direction is refused too.
        mirror = anti_unify(right, left, bijective_holes=True)
        self.assertEqual(mirror["refusal"], "inconsistent-substitution")
        self.assertEqual(anti_unify(right, left)["status"], "proposed")

    def test_same_ordered_mismatch_reuses_one_hole(self):
        left = _app(_const("f"), _const("a"), _const("a"))
        right = _app(_const("f"), _const("b"), _const("b"))
        for kwargs in ({}, {"bijective_holes": True}):
            got = anti_unify(left, right, **kwargs)
            self.assertEqual(got["status"], "proposed")
            self.assertEqual(len(got["holes"]), 1)
            self.assertEqual(
                substitute(got["template"], got["substitutions"][0]), left)
            self.assertEqual(
                substitute(got["template"], got["substitutions"][1]), right)


class TestAntiUnifyProjLetCapture(unittest.TestCase):
    def test_proj_capture_refused_and_plain_proj_proposed(self):
        # forall x, f (proj S 0 x) vs forall x, f (proj S 0 a): the hole
        # would capture the surrounding binder through the projection.
        captured = anti_unify(
            _pi(_const("Nat"),
                _app(_const("f"), ["proj", "S", 0, _v(0)])),
            _pi(_const("Nat"),
                _app(_const("f"), ["proj", "S", 0, _const("a")])))
        self.assertEqual(captured["status"], "refused")
        self.assertEqual(captured["refusal"], "capture")

        left = _app(_const("f"), ["proj", "S", 0, _const("a")])
        right = _app(_const("f"), ["proj", "S", 0, _const("b")])
        got = anti_unify(left, right)
        self.assertEqual(got["status"], "proposed")
        self.assertEqual(substitute(got["template"], got["substitutions"][0]),
                         left)
        self.assertEqual(substitute(got["template"], got["substitutions"][1]),
                         right)

    def test_let_capture_refused_and_plain_let_proposed(self):
        # The let value sits outside the let binder but inside the pi
        # binder: a hole there over v0 captures the pi binder.
        captured = anti_unify(
            _pi(_const("Nat"), _app(
                _const("f"),
                ["let", False, _const("Nat"), _v(0), _v(0)])),
            _pi(_const("Nat"), _app(
                _const("f"),
                ["let", False, _const("Nat"), _const("a"), _v(0)])))
        self.assertEqual(captured["status"], "refused")
        self.assertEqual(captured["refusal"], "capture")

        left = ["let", False, _const("Nat"), _const("a"), _v(0)]
        right = ["let", False, _const("Nat"), _const("b"), _v(0)]
        got = anti_unify(left, right)
        self.assertEqual(got["status"], "proposed")
        self.assertEqual(substitute(got["template"], got["substitutions"][0]),
                         left)
        self.assertEqual(substitute(got["template"], got["substitutions"][1]),
                         right)


class TestCompressionReplayBindingGate(unittest.TestCase):
    RELATION = "exact structural agreement"
    PAYLOAD = "cert-payload"  # 12 certificate bytes

    def _account(self, bindings_marker):
        digest = hashlib.sha256(self.PAYLOAD.encode("utf-8")).hexdigest()
        cert = {"payload": self.PAYLOAD, "digest": digest,
                "relation": self.RELATION}
        kwargs = dict(
            source_bytes=8, expressions=[_const("f")],
            statements=[_const("f")], proofs=[], certificates=[cert],
            relation=self.RELATION, collection_cost=100,
            generator_cost=10, substitution_cost=5, adapter_cost=3,
            residual_cost=2)
        if bindings_marker is not None:
            kwargs["replay_bindings"] = bindings_marker(digest)
        return compression_account(**kwargs)

    def _binding(self, digest, **over):
        fields = dict(payload_digest=digest, relation=self.RELATION,
                      replay_passed=True,
                      environment_kind=FULL_ENVIRONMENT_KIND,
                      toolchain="4.35.0")
        fields.update(over)
        return ReplayBinding(**fields)

    def test_self_hashed_certificate_stays_unbound(self):
        account = self._account(None)
        self.assertEqual(account["consolidation_status"],
                         "replay-evidence-unbound")
        self.assertEqual(account["consolidation_ratio"], "unmeasured")
        self.assertIsNone(account["consolidation_ratio_exact"])
        self.assertIsNone(account["verified_mathematical_consolidation"])

    def test_bound_replay_reaches_exact_ratio(self):
        # denominator = 10 + 5 + 3 + 12 (certificate bytes) + 2 = 32.
        for make in (lambda d: [self._binding(d)],
                     lambda d: {d: self._binding(d)}):
            account = self._account(make)
            self.assertEqual(account["consolidation_status"],
                             "verified-relation")
            self.assertEqual(account["consolidation_ratio_exact"], [100, 32])
            self.assertEqual(account["consolidation_ratio"], 100 / 32)

    def test_defective_bindings_refuse(self):
        cases = [
            (lambda d: [self._binding("0" * 64)],
             "replay-evidence-unbound"),
            (lambda d: [self._binding(d, replay_passed=False)],
             "failed-rfl"),
            (lambda d: [self._binding(d, environment_kind="partial")],
             "replay-evidence-unbound"),
            (lambda d: [self._binding(d, relation="transport")],
             "unrelated-certificate"),
            (lambda d: [self._binding(d, stale=True)],
             "stale-certificate"),
            (lambda d: [self._binding(d, axioms=("sorryAx",))],
             "sorryAx"),
        ]
        for make, status in cases:
            with self.subTest(status=status):
                account = self._account(make)
                self.assertEqual(account["consolidation_status"], status)
                self.assertEqual(account["consolidation_ratio"], "unmeasured")
                self.assertIsNone(account["consolidation_ratio_exact"])


class TestEvaluateBinaryTransport(unittest.TestCase):
    def test_binary_transport_detected(self):
        # forall x y, combine (norm x) (norm y) = norm (append x y)
        ty = _pi(_c("X"), _pi(_c("X"), _app(
            _c("Eq"), _c("X"),
            _app(_c("combine"), _app(_c("norm"), _v(1)),
                 _app(_c("norm"), _v(0))),
            _app(_c("norm"), _app(_c("append"), _v(1), _v(0))))))
        self.assertIn(("binary_transport", "norm"), law_roles(ty))

    def test_round_trip_requires_identity_recovery(self):
        # forall x, decode (norm x) = x
        identity = _pi(_c("X"), _app(
            _c("Eq"), _c("X"),
            _app(_c("decode"), _app(_c("norm"), _v(0))), _v(0)))
        self.assertIn(("round_trip", "norm"), law_roles(identity))
        # forall x, decode (norm x) = labels x: readout recovery is not
        # a round trip.
        readout = _pi(_c("X"), _app(
            _c("Eq"), _c("X"),
            _app(_c("decode"), _app(_c("norm"), _v(0))),
            _app(_c("labels"), _v(0))))
        self.assertNotIn(("round_trip", "norm"), law_roles(readout))


class TestParseImportFacts(unittest.TestCase):
    def test_comments_and_body_phantoms_ignored(self):
        text = """\
/-- Module doc.
import Phantom.Doc
-/
/- outer
/- inner
import Phantom.Inner
-/
import Phantom.StillComment
-/
-- import Phantom.Line
prelude
module
import Real.One
public import all Aleph.«0.0.0.0.0.Mark»
meta import Real.Meta
public meta import Real.PublicMeta
private import Real.Private

theorem t : True := by
  trivial
import Phantom.Body
def s := "import Phantom.Str"
"""
        targets, modifiers, anomalies = parse_import_facts(text)
        self.assertEqual(targets, [
            "Aleph.«0.0.0.0.0.Mark»", "Real.Meta", "Real.One",
            "Real.Private", "Real.PublicMeta"])
        self.assertEqual(modifiers, {
            "Aleph.«0.0.0.0.0.Mark»": ["all", "public"],
            "Real.Meta": ["meta"],
            "Real.Private": ["private"],
            "Real.PublicMeta": ["meta", "public"],
        })
        self.assertEqual(anomalies, 0)

    def test_quoted_identifier_comment_markers_preserved(self):
        text = ("import Aleph.«foo--bar»\n"
                "import Aleph.«a/-b» -- trailing comment\n"
                "theorem t : True := trivial\n")
        targets, _modifiers, anomalies = parse_import_facts(text)
        self.assertEqual(targets, ["Aleph.«a/-b»", "Aleph.«foo--bar»"])
        self.assertEqual(anomalies, 0)

    def test_non_lean_full_scan(self):
        text = "def s := 1\nimport Side.One\n"
        self.assertEqual(parse_import_facts(text)[0], [])
        self.assertEqual(
            parse_import_facts(text, lean_header_only=False)[0],
            ["Side.One"])


if __name__ == "__main__":
    unittest.main()
