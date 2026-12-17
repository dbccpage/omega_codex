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

from aleph_ir.compression import (  # noqa: E402
    FULL_ENVIRONMENT_KIND, AssertedReplayBinding,
    CheckerValidatedReplay, CheckerValidationUnavailable, ReplayBinding,
    _exact_ratio, checker_validate_replay, compression_account)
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
    # Authority repair: a caller-constructed binding is a claim, not a
    # check.  However complete and consistent its fields, it must
    # never reach verified-relation or a ratio.  Only sealed
    # CheckerValidatedReplay minted by checker_validate_replay could,
    # and that producer refuses until a real payload checker exists.
    RELATION = "exact structural agreement"
    PAYLOAD = "cert-payload"  # 12 certificate bytes
    MANIFEST = hashlib.sha256(b"env-manifest").hexdigest()

    def _account(self, bindings_marker, cert_over=None, **account_over):
        digest = hashlib.sha256(self.PAYLOAD.encode("utf-8")).hexdigest()
        cert = {"payload": self.PAYLOAD, "digest": digest,
                "relation": self.RELATION}
        cert.update(cert_over or {})
        kwargs = dict(
            source_bytes=8, expressions=[_const("f")],
            statements=[_const("f")], proofs=[], certificates=[cert],
            relation=self.RELATION, collection_cost=100,
            generator_cost=10, substitution_cost=5, adapter_cost=3,
            residual_cost=2)
        if bindings_marker is not None:
            kwargs["replay_bindings"] = bindings_marker(digest)
        kwargs.update(account_over)
        return compression_account(**kwargs)

    def _binding(self, digest, **over):
        # A *perfect* fabricated binding: every bound field present
        # and consistent.  It still must not verify.
        fields = dict(
            payload_digest=digest, relation=self.RELATION,
            checker_result="passed",
            environment_kind=FULL_ENVIRONMENT_KIND,
            environment_manifest_digest=self.MANIFEST,
            toolchain="leanprover/lean4:v4.35.0",
            checker_id="aleph-ir-payload-checker",
            checker_version="1.0.0")
        fields.update(over)
        return ReplayBinding(**fields)

    def assertRefused(self, account, status):
        self.assertEqual(account["consolidation_status"], status)
        self.assertEqual(account["consolidation_ratio"], "unmeasured")
        self.assertIsNone(account["consolidation_ratio_exact"])
        self.assertIsNone(account["verified_mathematical_consolidation"])
        self.assertIsNone(account["certificate_cost"])

    def test_self_hashed_certificate_stays_unbound(self):
        account = self._account(None)
        self.assertRefused(account, "replay-evidence-unbound")
        self.assertEqual(account["replay_evidence_class"], "none")

    def test_fabricated_binding_never_verifies(self):
        # Regression for the self-authorization defect: this exact
        # shape previously reached verified-relation with ratio
        # [100, 32].  List, dict-keyed, single-record, and
        # replay_evidence spellings all refuse identically.
        for make in (lambda d: [self._binding(d)],
                     lambda d: {d: self._binding(d)},
                     lambda d: self._binding(d)):
            account = self._account(make)
            self.assertRefused(account, "caller-asserted-replay")
            self.assertEqual(account["replay_evidence_class"],
                             "caller-asserted")
        digest = hashlib.sha256(self.PAYLOAD.encode("utf-8")).hexdigest()
        account = self._account(
            None, replay_evidence=[self._binding(digest)],
            expected_environment_manifest_digest=self.MANIFEST,
            expected_toolchain="leanprover/lean4:v4.35.0")
        self.assertRefused(account, "caller-asserted-replay")
        # The deprecated replay_passed spelling is still only asserted.
        legacy = AssertedReplayBinding(
            payload_digest=digest, relation=self.RELATION,
            replay_passed=True, environment_kind=FULL_ENVIRONMENT_KIND,
            environment_manifest_digest=self.MANIFEST,
            toolchain="leanprover/lean4:v4.35.0",
            checker_id="aleph-ir-payload-checker",
            checker_version="1.0.0")
        self.assertEqual(legacy.checker_result, "passed")
        self.assertRefused(self._account(lambda d: [legacy]),
                           "caller-asserted-replay")
        # A plain dict with every field is not evidence at all.
        forged = {"payload_digest": digest, "relation": self.RELATION,
                  "checker_result": "passed",
                  "environment_kind": FULL_ENVIRONMENT_KIND,
                  "environment_manifest_digest": self.MANIFEST,
                  "toolchain": "leanprover/lean4:v4.35.0",
                  "checker_id": "aleph-ir-payload-checker",
                  "checker_version": "1.0.0"}
        self.assertRefused(self._account(lambda d: {d: forged}),
                           "replay-evidence-unbound")

    def test_validated_evidence_cannot_be_caller_constructed(self):
        digest = hashlib.sha256(self.PAYLOAD.encode("utf-8")).hexdigest()
        with self.assertRaises(TypeError):
            CheckerValidatedReplay(
                payload_digest=digest, relation=self.RELATION,
                checker_result="passed",
                environment_kind=FULL_ENVIRONMENT_KIND,
                environment_manifest_digest=self.MANIFEST,
                toolchain="leanprover/lean4:v4.35.0",
                checker_id="aleph-ir-payload-checker",
                checker_version="1.0.0")
        # Bypassing __init__ still fails the seal check at account time.
        forged = object.__new__(CheckerValidatedReplay)
        for name, value in dict(
                payload_digest=digest, relation=self.RELATION,
                checker_result="passed",
                environment_kind=FULL_ENVIRONMENT_KIND,
                environment_manifest_digest=self.MANIFEST,
                toolchain="leanprover/lean4:v4.35.0",
                checker_id="aleph-ir-payload-checker",
                checker_version="1.0.0", axioms=(), stale=False,
                replay_passed=True, _seal="0" * 64).items():
            object.__setattr__(forged, name, value)
        self.assertRefused(self._account(lambda d: [forged]),
                           "checker-evidence-invalid")

    def test_checker_producer_refuses_without_payload_checker(self):
        # No trustworthy validation is available in this tree, so the
        # sole legitimate producer refuses rather than simulating.
        with self.assertRaises(CheckerValidationUnavailable):
            checker_validate_replay(self.PAYLOAD, self.RELATION)
        with self.assertRaises(ValueError):
            checker_validate_replay(self.PAYLOAD, "transport")

    def test_exact_ratio_arithmetic_retained(self):
        # Denominator would be 10 + 5 + 3 + 12 + 2 = 32 on a verified
        # account; the exact-integer pair is retained for that path
        # and is never reported for the unverified accounts above.
        self.assertEqual(_exact_ratio(100, 32), [100, 32])
        self.assertIsNone(_exact_ratio(100, 0))
        self.assertIsNone(_exact_ratio(0, 32))
        self.assertIsNone(_exact_ratio(100, None))
        self.assertIsNone(_exact_ratio(True, 32))

    def test_defective_bindings_refuse(self):
        cases = [
            # Binding for a different payload digest.
            (lambda d: [self._binding("0" * 64)], {},
             "replay-evidence-unbound"),
            # Checker result failed / missing / unresolved.
            (lambda d: [self._binding(d, checker_result="failed")], {},
             "failed-rfl"),
            (lambda d: [self._binding(d, checker_result="")], {},
             "checker-evidence-missing"),
            (lambda d: [self._binding(d, checker_result="unresolved")],
             {}, "checker-evidence-missing"),
            # Missing checker evidence: identity, version, manifest,
            # toolchain.
            (lambda d: [self._binding(d, checker_id="")], {},
             "checker-evidence-missing"),
            (lambda d: [self._binding(d, checker_version="")], {},
             "checker-evidence-missing"),
            (lambda d: [self._binding(d, environment_manifest_digest="")],
             {}, "checker-evidence-missing"),
            (lambda d: [self._binding(d, toolchain="")], {},
             "checker-evidence-missing"),
            # Mismatched environment: partial kind, manifest digest
            # against the expected current environment, manifest
            # digest against the certificate.
            (lambda d: [self._binding(d, environment_kind="partial")],
             {}, "environment-mismatch"),
            (lambda d: [self._binding(d)],
             {"expected_environment_manifest_digest": "f" * 64},
             "environment-mismatch"),
            (lambda d: [self._binding(d)], {},
             "environment-mismatch"),
            # Mismatched toolchain against expected / certificate.
            (lambda d: [self._binding(d)],
             {"expected_toolchain": "leanprover/lean4:v4.33.0"},
             "toolchain-mismatch"),
            # Mismatched relation, stale, forbidden axioms.
            (lambda d: [self._binding(d, relation="transport")], {},
             "unrelated-certificate"),
            (lambda d: [self._binding(d, stale=True)], {},
             "stale-certificate"),
            (lambda d: [self._binding(d, axioms=("sorryAx",))], {},
             "sorryAx"),
            (lambda d: [self._binding(d, axioms=("Lean.ofReduceBool",))],
             {}, "forbidden-axiom"),
        ]
        cert_overs = [None] * len(cases)
        cert_overs[10] = {"environment_manifest_digest": "e" * 64}
        for (make, account_over, status), cert_over in zip(
                cases, cert_overs):
            with self.subTest(status=status, cert_over=cert_over,
                              account_over=account_over):
                account = self._account(make, cert_over=cert_over,
                                        **account_over)
                self.assertRefused(account, status)

    def test_changed_payload_refuses(self):
        # Payload changed, digest not recomputed: byte-integrity fail.
        account = self._account(
            lambda d: [self._binding(d)],
            cert_over={"payload": "cert-payload-tampered"})
        self.assertRefused(account, "bogus-certificate")
        # Payload changed and re-hashed: the binding minted for the
        # old payload no longer binds the new digest.
        changed = "cert-payload-v2"
        changed_digest = hashlib.sha256(
            changed.encode("utf-8")).hexdigest()
        account = self._account(
            lambda d: [self._binding(d)],
            cert_over={"payload": changed, "digest": changed_digest})
        self.assertRefused(account, "replay-evidence-unbound")
        # Certificate-level stale / forbidden axioms refuse before
        # any evidence is consulted.
        self.assertRefused(
            self._account(lambda d: [self._binding(d)],
                          cert_over={"stale": True}),
            "stale-certificate")
        self.assertRefused(
            self._account(lambda d: [self._binding(d)],
                          cert_over={"axioms": ["sorryAx"]}),
            "sorryAx")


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
/- Module comment.
import Phantom.Doc
-/
/- outer
/- inner
import Phantom.Inner
-/
import Phantom.StillComment
-/
-- import Phantom.Line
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
