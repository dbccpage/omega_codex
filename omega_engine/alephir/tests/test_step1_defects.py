"""Step-1 defect regressions: generalize, compression, evaluate, inventory.

Each test pins a defect that previously produced a wrong (not merely
missing) result: inconsistent-substitution refusal of a specialization,
capture through proj/let, a self-hashed certificate reaching a ratio,
binary_transport never firing in evaluate.law_roles, and phantom
imports from comments/bodies in inventory.parse_import_facts.
AuthorityEffect: None.
"""
import hashlib
import inspect
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir.domain import compression as compression_module
from aleph_ir.domain.compression import (  # noqa: E402
    FULL_ENVIRONMENT_KIND, AssertedReplayBinding,
    CheckerValidationUnavailable, ReplayBinding,
    _exact_ratio, checker_validate_replay, compression_account)
from aleph_ir.domain.evaluate_methods import law_roles  # noqa: E402
from aleph_ir.domain.generalize import anti_unify, substitute  # noqa: E402
from aleph_ir.domain.module_identity import parse_import_facts  # noqa: E402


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
    # never reach verified-relation or a ratio.  The dormant sealed
    # minting machinery was deleted outright, and the producer seam
    # checker_validate_replay refuses until a real payload checker
    # exists, so verified-relation is unconditionally unreachable.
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
            None, replay_evidence=[self._binding(digest)])
        self.assertRefused(account, "caller-asserted-replay")
        # Caller-supplied expected environment/toolchain values are
        # not independent evidence of current-environment
        # applicability, so the account accepts no such parameters:
        # matching two caller strings must not enable verification,
        # and omitting them must not either (asserted above).
        params = inspect.signature(compression_account).parameters
        self.assertNotIn("expected_environment_manifest_digest", params)
        self.assertNotIn("expected_toolchain", params)
        with self.assertRaises(TypeError):
            self._account(
                lambda d: [self._binding(d)],
                expected_environment_manifest_digest=self.MANIFEST,
                expected_toolchain="leanprover/lean4:v4.35.0")
        # A perfect claim about an arbitrary historical environment
        # is still only a claim.
        self.assertRefused(
            self._account(lambda d: [self._binding(
                d, environment_manifest_digest="a" * 64,
                toolchain="anything", checker_id="x",
                checker_version="9")]),
            "caller-asserted-replay")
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

    def test_no_dormant_minting_machinery(self):
        # Prefer deletion: no seal or mint function remains executable
        # behind a private name.  ALEPHIR_REFACTOR_004 reintroduced
        # ``CheckerValidatedReplay`` as the output of the receipt-bound
        # ``checker_validate_replay`` (no longer dormant); the account
        # re-validates its receipt, so a hand-built one confers nothing
        # (tests/test_phase04_replay_receipt.py).
        for name in ("_mint_checker_validated",
                     "_seal_for", "_seal_valid", "_SEAL_KEY",
                     "_BOUND_FIELDS"):
            self.assertFalse(hasattr(compression_module, name), name)
        # A partially initialized asserted record neither crashes
        # nor verifies.  Unset defaulted fields read as the dataclass
        # defaults, i.e. exactly the equivalent sparse claim, so it
        # refuses as missing checker evidence; a record too partial
        # to name its payload, or tampered into a wrong shape,
        # refuses as malformed evidence.
        digest = hashlib.sha256(self.PAYLOAD.encode("utf-8")).hexdigest()
        partial = object.__new__(AssertedReplayBinding)
        object.__setattr__(partial, "payload_digest", digest)
        object.__setattr__(partial, "relation", self.RELATION)
        account = self._account(lambda d: [partial])
        self.assertRefused(account, "checker-evidence-missing")
        self.assertEqual(account["replay_evidence_class"],
                         "caller-asserted")
        empty = object.__new__(AssertedReplayBinding)
        account = self._account(lambda d: [empty])
        self.assertRefused(account, "malformed-replay-evidence")
        self.assertEqual(account["replay_evidence_class"], "none")
        tampered = self._binding(digest)
        object.__setattr__(tampered, "axioms", 42)
        self.assertRefused(self._account(lambda d: [tampered]),
                           "malformed-replay-evidence")
        object.__setattr__(tampered, "axioms", ())
        object.__setattr__(tampered, "checker_id", 42)
        self.assertRefused(self._account(lambda d: [tampered]),
                           "malformed-replay-evidence")

    def test_checker_producer_refuses_without_payload_checker(self):
        # Without a replay receipt the sole legitimate producer refuses
        # rather than simulating (receipt path: test_phase04_*).
        with self.assertRaises(CheckerValidationUnavailable):
            checker_validate_replay(self.PAYLOAD, self.RELATION)
        with self.assertRaises(ValueError):
            checker_validate_replay(self.PAYLOAD, "transport")
        # No caller-supplied environment seam confers anything.
        self.assertNotIn(
            "environment",
            inspect.signature(checker_validate_replay).parameters)

    def test_exact_ratio_arithmetic_retained(self):
        # Denominator would be 10 + 5 + 3 + 12 + 2 = 32 on a verified
        # account; the exact-integer pair is retained for that path
        # and is never reported for the unverified accounts above.
        self.assertEqual(_exact_ratio(100, 32), [100, 32])
        # Zero collection is a real zero, distinct from missing;
        # the denominator must be positive.
        self.assertEqual(_exact_ratio(0, 32), [0, 32])
        self.assertIsNone(_exact_ratio(100, 0))
        self.assertIsNone(_exact_ratio(0, 0))
        self.assertIsNone(_exact_ratio(100, None))
        self.assertIsNone(_exact_ratio(None, 32))
        self.assertIsNone(_exact_ratio(True, 32))
        self.assertIsNone(_exact_ratio(100, True))
        self.assertIsNone(_exact_ratio(-1, 32))
        self.assertIsNone(_exact_ratio(100, -32))
        self.assertIsNone(_exact_ratio(100.0, 32))
        self.assertIsNone(_exact_ratio("100", 32))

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
            # Mismatched environment: partial kind, and manifest
            # digest against the certificate's claim.
            (lambda d: [self._binding(d, environment_kind="partial")],
             {}, "environment-mismatch"),
            (lambda d: [self._binding(d)], {},
             "environment-mismatch"),
            # Malformed manifest digest format.
            (lambda d: [self._binding(
                d, environment_manifest_digest="not-hex")], {},
             "invalid-digest"),
            # Mismatched toolchain against the certificate.
            (lambda d: [self._binding(d)], {},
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
        cert_overs[9] = {"environment_manifest_digest": "e" * 64}
        cert_overs[11] = {"toolchain": "leanprover/lean4:v4.33.0"}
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


    def test_evidence_selection_is_order_independent(self):
        digest = hashlib.sha256(self.PAYLOAD.encode("utf-8")).hexdigest()
        perfect = self._binding(digest)
        # Identical duplicates are one claim repeated.
        account = self._account(lambda d: [perfect, self._binding(d)])
        self.assertRefused(account, "caller-asserted-replay")
        self.assertEqual(account["replay_evidence_class"],
                         "caller-asserted")
        # Hard defects refuse by name in either order; a perfect
        # claim beside them does not mask or outrank them.
        for over, status in (
                ({"checker_result": "failed"}, "failed-rfl"),
                ({"stale": True}, "stale-certificate"),
                ({"axioms": ("sorryAx",)}, "sorryAx")):
            defective = self._binding(digest, **over)
            for records in ([defective, perfect], [perfect, defective]):
                with self.subTest(status=status, records=records):
                    self.assertRefused(
                        self._account(lambda d, r=records: r), status)
        # Disagreeing non-hard claims about the same payload and
        # relation conflict, in either order, instead of the first
        # record winning.
        for over in ({"checker_version": "2.0.0"},
                     {"environment_manifest_digest": "b" * 64},
                     {"checker_id": ""},
                     {"toolchain": "leanprover/lean4:v4.33.0"}):
            other = self._binding(digest, **over)
            for records in ([other, perfect], [perfect, other]):
                with self.subTest(over=over):
                    self.assertRefused(
                        self._account(lambda d, r=records: r),
                        "conflicting-replay-evidence")
        # A different relation for the same digest neither masks an
        # applicable claim nor conflicts with it; alone it is
        # unrelated and contributes no evidence class.
        other_relation = self._binding(digest, relation="transport")
        for records in ([other_relation, perfect],
                        [perfect, other_relation]):
            account = self._account(lambda d, r=records: r)
            self.assertRefused(account, "caller-asserted-replay")
            self.assertEqual(account["replay_evidence_class"],
                             "caller-asserted")
        account = self._account(lambda d: [other_relation])
        self.assertRefused(account, "unrelated-certificate")
        self.assertEqual(account["replay_evidence_class"], "none")
        # Unrelated evidence (different digest) beside an applicable
        # claim is ignored; alone it is unbound with class "none":
        # the class comes only from applicable evidence.
        unrelated = self._binding("0" * 64)
        account = self._account(lambda d: [unrelated, perfect])
        self.assertRefused(account, "caller-asserted-replay")
        account = self._account(lambda d: [unrelated])
        self.assertRefused(account, "replay-evidence-unbound")
        self.assertEqual(account["replay_evidence_class"], "none")
        # No certificate, or a non-verifiable relation, makes no
        # evidence applicable however perfect the claim.
        account = self._account(lambda d: [perfect], certificates=[])
        self.assertRefused(account, "certificates-absent")
        self.assertEqual(account["replay_evidence_class"], "none")
        account = self._account(
            lambda d: [self._binding(d, relation="transport")],
            cert_over={"relation": "transport"}, relation="transport")
        self.assertEqual(
            account["consolidation_status"],
            "not-verified-mathematical-consolidation")
        self.assertIsNone(account["consolidation_ratio"])
        self.assertIsNone(account["consolidation_ratio_exact"])
        self.assertIsNone(account["verified_mathematical_consolidation"])
        self.assertEqual(account["replay_evidence_class"], "none")

    def test_evidence_containers(self):
        digest = hashlib.sha256(self.PAYLOAD.encode("utf-8")).hexdigest()
        perfect = self._binding(digest)
        # Dict addressing: applicable only under its own digest key,
        # alongside unrelated entries.
        account = self._account(
            lambda d: {"0" * 64: self._binding("0" * 64), d: perfect})
        self.assertRefused(account, "caller-asserted-replay")
        self.assertEqual(account["replay_evidence_class"],
                         "caller-asserted")
        account = self._account(lambda d: {"0" * 64: perfect})
        self.assertRefused(account, "replay-evidence-unbound")
        self.assertEqual(account["replay_evidence_class"], "none")
        # Malformed dict values are non-evidence, not unwrapped.
        for value in ([perfect], "record", 42, None):
            with self.subTest(value=value):
                account = self._account(lambda d, v=value: {d: v})
                self.assertRefused(account, "replay-evidence-unbound")
                self.assertEqual(account["replay_evidence_class"], "none")
        with self.assertRaises(ValueError):
            self._account(lambda d: {42: perfect})
        # Malformed containers are shape errors.
        for bad in (42, "abc", b"abc", object()):
            with self.subTest(bad=type(bad).__name__):
                with self.assertRaises(ValueError):
                    self._account(lambda d, b=bad: b)
        # Simultaneous spellings refuse even if one is empty.
        with self.assertRaises(ValueError):
            self._account(lambda d: [perfect], replay_evidence=[])
        with self.assertRaises(ValueError):
            self._account(lambda d: [], replay_evidence=[perfect])
        # One-shot generators are materialized exactly once, for
        # evidence and for certificates alike.
        consumed = []

        def evidence_gen():
            consumed.append("evidence")
            yield perfect
            yield self._binding(digest)

        account = self._account(lambda d: evidence_gen())
        self.assertRefused(account, "caller-asserted-replay")
        self.assertEqual(consumed, ["evidence"])

        cert = {"payload": self.PAYLOAD, "digest": digest,
                "relation": self.RELATION}

        def cert_gen():
            consumed.append("certificates")
            yield dict(cert)
            yield dict(cert)

        account = self._account(lambda d: [perfect],
                                certificates=cert_gen())
        self.assertRefused(account, "caller-asserted-replay")
        self.assertEqual(consumed, ["evidence", "certificates"])
        # Multiple certificates refuse by fixed precedence in either
        # order (bogus outranks caller-asserted; sorryAx outranks
        # bogus).
        bogus = dict(cert, payload="tampered")
        sorry = dict(cert, axioms=["sorryAx"])
        for certs, status in (([cert, bogus], "bogus-certificate"),
                              ([bogus, cert], "bogus-certificate"),
                              ([bogus, sorry], "sorryAx"),
                              ([sorry, bogus], "sorryAx")):
            with self.subTest(status=status):
                self.assertRefused(
                    self._account(lambda d: [perfect],
                                  certificates=certs), status)
        # Malformed certificate containers refuse, never iterate
        # characters or keys.
        for bad in ("cert", b"cert", dict(cert), 42):
            with self.subTest(bad=type(bad).__name__):
                self.assertRefused(
                    self._account(lambda d: [perfect], certificates=bad),
                    "bogus-certificate")

    def test_malformed_inputs_refuse_or_raise_documented(self):
        digest = hashlib.sha256(self.PAYLOAD.encode("utf-8")).hexdigest()
        perfect = self._binding(digest)
        # Unhashable / non-string relation is a ValueError, not a
        # TypeError from a frozenset lookup.
        for bad_relation in ([], {}, 42, None, "\ud800"):
            with self.subTest(relation=repr(bad_relation)):
                with self.assertRaises(ValueError):
                    self._account(lambda d: [perfect],
                                  relation=bad_relation)
                with self.assertRaises(ValueError):
                    checker_validate_replay(self.PAYLOAD, bad_relation)
        # Invalid-unicode payload: documented refusal in the
        # account, ValueError from the producer seam (not masked as
        # checker unavailability).
        self.assertRefused(
            self._account(lambda d: [perfect],
                          cert_over={"payload": "\ud800"}),
            "bogus-certificate")
        with self.assertRaises(ValueError):
            checker_validate_replay("\ud800", self.RELATION)
        with self.assertRaises(ValueError):
            checker_validate_replay("", self.RELATION)
        # Axioms: a bare string is one axiom; non-iterable or
        # non-string axioms are malformed, never iterated blindly.
        self.assertRefused(
            self._account(lambda d: [perfect],
                          cert_over={"axioms": "sorryAx"}), "sorryAx")
        self.assertRefused(
            self._account(lambda d: [perfect],
                          cert_over={"axioms": 42}), "bogus-certificate")
        self.assertRefused(
            self._account(lambda d: [perfect],
                          cert_over={"axioms": [42]}),
            "bogus-certificate")
        # sorryAx outranks other forbidden markers in either order.
        for axioms in (["Lean.ofReduceBool", "sorryAx"],
                       ["sorryAx", "Lean.ofReduceBool"]):
            self.assertRefused(
                self._account(lambda d: [perfect],
                              cert_over={"axioms": axioms}), "sorryAx")
        for kwargs in ({"axioms": 42}, {"axioms": [42]},
                       {"axioms": b"sorryAx"}, {"stale": "yes"},
                       {"replay_passed": "yes"},
                       {"checker_id": 42},
                       {"payload_digest": "\ud800"}):
            with self.subTest(kwargs=kwargs):
                with self.assertRaises(ValueError):
                    self._binding(digest, **kwargs)
        # Invalid digests refuse by name, distinct from a valid
        # digest that merely mismatches the payload (bogus).
        for bad_digest in ("zz", digest.upper(), digest[:63], 42, ""):
            with self.subTest(digest=repr(bad_digest)):
                self.assertRefused(
                    self._account(lambda d: [perfect],
                                  cert_over={"digest": bad_digest}),
                    "invalid-digest")
        self.assertRefused(self._account(lambda d: [self._binding("zz")]),
                           "invalid-digest")
        # Non-bool stale / empty payload on the certificate.
        self.assertRefused(
            self._account(lambda d: [perfect],
                          cert_over={"stale": "yes"}),
            "bogus-certificate")
        empty_digest = hashlib.sha256(b"").hexdigest()
        self.assertRefused(
            self._account(lambda d: [perfect],
                          cert_over={"payload": "",
                                     "digest": empty_digest}),
            "bogus-certificate")
        # Shape errors in collections and costs.
        for over in ({"expressions": 42}, {"statements": "tree"},
                     {"proofs": 42}, {"source_bytes": "8"},
                     {"source_bytes": -1}, {"source_bytes": True},
                     {"collection_cost": -1},
                     {"generator_cost": 1.5},
                     {"residual_cost": "2"},
                     {"replay_cost": False}):
            with self.subTest(over=over):
                with self.assertRaises(ValueError):
                    self._account(lambda d: [perfect], **over)

    def test_zero_missing_and_declared_costs(self):
        digest = hashlib.sha256(self.PAYLOAD.encode("utf-8")).hexdigest()
        perfect = self._binding(digest)
        # Declared, not measured.
        account = self._account(lambda d: [perfect])
        self.assertEqual(account["encoding_cost_basis"],
                         "declared-not-measured")
        # Zero costs stay zero and distinct from missing; the
        # unverified ratio is withheld at zero and at positive
        # would-be denominators alike.
        account = self._account(
            lambda d: [perfect], collection_cost=0, generator_cost=0,
            substitution_cost=0, adapter_cost=0, residual_cost=0,
            replay_cost=0, source_bytes=0, proofs=[])
        self.assertRefused(account, "caller-asserted-replay")
        self.assertEqual(account["collection_cost"], 0)
        self.assertEqual(account["generator_cost"], 0)
        self.assertEqual(account["replay_cost"], 0)
        self.assertEqual(account["source_cost"], 0)
        self.assertEqual(account["proof_nodes"], 0)
        self.assertEqual(account["proof_cost"], 0)
        account = self._account(
            lambda d: [perfect], collection_cost=None,
            generator_cost=None, replay_cost=None, source_bytes=None,
            proofs=None, statements=None)
        self.assertRefused(account, "caller-asserted-replay")
        self.assertIsNone(account["collection_cost"])
        self.assertIsNone(account["generator_cost"])
        self.assertIsNone(account["replay_cost"])
        self.assertIsNone(account["source_cost"])
        self.assertIsNone(account["proof_nodes"])
        self.assertIsNone(account["proof_cost"])
        self.assertIsNone(account["statement_nodes"])
        self.assertIsNone(account["statement_cost"])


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
