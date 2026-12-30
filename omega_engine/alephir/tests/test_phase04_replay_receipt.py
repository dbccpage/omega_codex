"""ALEPHIR_REFACTOR_004: receipt integrity, and no receipt authority.

AuthorityEffect: None.

Unit cases use the shared receipt cases file
(tests/fixtures/replay_receipt_v1/cases.json), which the Rust accounting
unit test reads too, so both validators are held to the same codes.  The
live case mints genuine receipts from real hardened ``verify_pairs`` runs
on a compiled module; after the final repair (F01/F02) none of them, nor
any self-sealed receipt, establishes verified consolidation.

Run:  python3 -m unittest tests.test_phase04_replay_receipt -v
"""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.domain import replay_receipt as rr  # noqa: E402
from aleph_ir.domain.compression import (  # noqa: E402
    CheckerValidationRefused, ReceiptIntegrity,
    CheckerValidationUnavailable, checker_validate_replay,
    compression_account,
)

CASES = Path(__file__).resolve().parent / "fixtures" / "replay_receipt_v1" \
    / "cases.json"
PAYLOAD = "candidate archive bytes"
PAYLOAD_SHA = hashlib.sha256(PAYLOAD.encode("utf-8")).hexdigest()
TOOLCHAIN = "Lean (version 4.35.0, x86_64-unknown-linux-gnu, Release)"
RELATION = "propositional equality"


def good_body():
    return {
        "schema": rr.REPLAY_RECEIPT_SCHEMA, "authority_effect": "None",
        "payload_sha256": PAYLOAD_SHA, "left": "Corpus.foo",
        "right": "Corpus.bar", "relation": RELATION,
        "verify_class": "proved-propositional", "kernel_checked": True,
        "policy_checked": True, "edge_promoted": True,
        "axioms": ["propext"], "axiom_policy": "standard-mathematical",
        "toolchain": TOOLCHAIN,
        "checked_source_sha256": hashlib.sha256(b"src").hexdigest(),
        "checked_log_sha256": hashlib.sha256(b"log").hexdigest(),
        "verifier_sha256": hashlib.sha256(b"verifier").hexdigest(),
        "note": "é ünïcode survives canonical bytes",
    }


def account(cert_payload=PAYLOAD, evidence=None, **over):
    digest = hashlib.sha256(cert_payload.encode("utf-8")).hexdigest()
    kwargs = dict(
        source_bytes=8, expressions=[], statements=[], proofs=[],
        certificates=[{"payload": cert_payload, "digest": digest,
                       "relation": RELATION}],
        relation=RELATION, collection_cost=100, generator_cost=10,
        substitution_cost=5, adapter_cost=3, residual_cost=2,
        checker_evidence=evidence)
    kwargs.update(over)
    return compression_account(**kwargs)


class SharedCases(unittest.TestCase):
    def test_shared_cases_file(self):
        cases = json.loads(CASES.read_text(encoding="utf-8"))
        self.assertGreaterEqual(len(cases), 10)
        for case in cases:
            with self.subTest(case["name"]):
                try:
                    rr.validate_receipt(
                        case["receipt"],
                        payload_sha256=case["payload_sha256"],
                        observed_toolchain=case["toolchain"])
                    got = "ok"
                except rr.ReceiptRefused as exc:
                    got = exc.code
                self.assertEqual(got, case["expected"])


class CheckerValidateReplay(unittest.TestCase):
    def test_no_receipt_still_unavailable(self):
        with self.assertRaises(CheckerValidationUnavailable):
            checker_validate_replay(PAYLOAD, RELATION)

    def test_f01_self_sealed_receipt_cannot_verify(self):
        # F01 negative control: a syntactically valid receipt, every flag
        # true, digest recomputed, toolchain "observed" -- integrity holds,
        # authority does not.
        body = good_body()
        for flag in ("kernel_checked", "policy_checked", "edge_promoted"):
            body[flag] = True
        receipt = rr.seal(body)
        self.assertEqual(rr.receipt_digest(receipt), receipt["receipt_sha256"])
        integrity = checker_validate_replay(
            PAYLOAD, RELATION, receipt, observed_toolchain=TOOLCHAIN)
        self.assertIsInstance(integrity, ReceiptIntegrity)
        self.assertEqual(integrity.authority, "integrity-only")
        out = account(evidence=[integrity])
        self.assertIsNone(out["verified_mathematical_consolidation"])
        self.assertEqual(out["consolidation_status"],
                         "archive-verification-unavailable")
        self.assertEqual(out["replay_evidence_class"], "receipt-integrity-only")
        self.assertIsNone(out["consolidation_ratio_exact"])
        self.assertIsNone(out["certificate_cost"])

    def test_refusals(self):
        cases = {
            "replay-receipt-toolchain-mismatch":
                lambda b: b.update(toolchain="Lean (version 4.34.0)"),
            "replay-receipt-axiom-outside-allowlist":
                lambda b: b.update(axioms=["propext", "Corpus.ax"]),
            "replay-receipt-circular":
                lambda b: b.update(right="Corpus.foo"),
            "replay-receipt-payload-mismatch":
                lambda b: b.update(payload_sha256="0" * 64),
            "replay-receipt-relation":
                lambda b: b.update(verify_class="specialized-agreement"),
        }
        for code, edit in cases.items():
            with self.subTest(code):
                body = good_body()
                edit(body)
                with self.assertRaises(CheckerValidationRefused) as ctx:
                    checker_validate_replay(PAYLOAD, RELATION, rr.seal(body),
                                            observed_toolchain=TOOLCHAIN)
                self.assertEqual(ctx.exception.code, code)
        tampered = rr.seal(good_body())
        tampered["axioms"] = []
        with self.assertRaises(CheckerValidationRefused) as ctx:
            checker_validate_replay(PAYLOAD, RELATION, tampered,
                                    observed_toolchain=TOOLCHAIN)
        self.assertEqual(ctx.exception.code, "replay-receipt-digest-mismatch")
        with self.assertRaises(CheckerValidationRefused):
            checker_validate_replay(PAYLOAD, "logical equivalence",
                                    rr.seal(good_body()),
                                    observed_toolchain=TOOLCHAIN)

    def test_hand_built_wrapper_confers_nothing(self):
        receipt = rr.seal(good_body())
        forged = ReceiptIntegrity(
            payload_sha256=PAYLOAD_SHA, relation=RELATION,
            observed_toolchain="Lean (version 9.9.9)",
            receipt_json=rr.canonical_bytes(receipt).decode("utf-8"),
            receipt_sha256=receipt["receipt_sha256"])
        out = account(evidence=[forged])
        self.assertIsNone(out["verified_mathematical_consolidation"])
        self.assertEqual(out["consolidation_status"],
                         "malformed-replay-evidence")
        integrity = checker_validate_replay(
            PAYLOAD, RELATION, receipt, observed_toolchain=TOOLCHAIN)
        other = account(cert_payload="another archive", evidence=[integrity])
        self.assertIsNone(other["verified_mathematical_consolidation"])
        self.assertEqual(other["consolidation_status"],
                         "replay-evidence-unbound")

    def test_hard_refusals_beat_receipt(self):
        integrity = checker_validate_replay(
            PAYLOAD, RELATION, rr.seal(good_body()),
            observed_toolchain=TOOLCHAIN)
        cert = {"payload": PAYLOAD, "digest": PAYLOAD_SHA,
                "relation": RELATION, "axioms": ["sorryAx"]}
        out = account(evidence=[integrity], certificates=[cert])
        self.assertEqual(out["consolidation_status"], "sorryAx")
        self.assertIsNone(out["verified_mathematical_consolidation"])


GOOD = """
namespace A
def S (n : Nat) : Prop := n = 0
end A
namespace B
def T (n : Nat) : Prop := 0 = n
end B
"""


def lean_available():
    try:
        from aleph_ir.infrastructure.export_ir_exe import (
            ExporterUnavailable, locate_native_exporter)
        from aleph_ir.infrastructure.verify_common import LeanEnv
        try:
            locate_native_exporter()
        except ExporterUnavailable:
            return False
        return Path(LeanEnv().resolved_lean()).exists()
    except RuntimeError:
        return False


@unittest.skipUnless(lean_available(), "needs lean and the native aleph-export-ir")
class LiveMint(unittest.TestCase):
    def test_mint_validate_account_and_refuse_specialized(self):
        from aleph_ir.infrastructure import replay_receipts
        from aleph_ir.infrastructure.verify_common import (
            CandidatePair, CheckSpec, LeanEnv)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = LeanEnv().resolved_lean()
            env = dict(LeanEnv(lean_path=(str(root),)).subprocess_env())
            (root / "Good.lean").write_text(GOOD, encoding="utf-8")
            proc = subprocess.run(
                [lean, "-o", "Good.olean", "Good.lean"], cwd=root, env=env,
                capture_output=True, text=True, check=False)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            lenv = LeanEnv(imports=("Good",), lean_path=(str(root),),
                           workdir=root / "checks")
            pair = CandidatePair("A.S", "B.T", checks=(CheckSpec(
                kind="iff", statement="∀ x, A.S x ↔ B.T x",
                proof_term="fun x => eq_comm"),))
            receipt = replay_receipts.mint_replay_receipt(PAYLOAD, pair, lenv)
            self.assertEqual(receipt["verify_class"], "proved-logical-iff")
            self.assertEqual(rr.receipt_digest(receipt),
                             receipt["receipt_sha256"])
            iff = "logical equivalence"

            def cert(payload):
                return {"payload": payload, "relation": iff,
                        "digest": hashlib.sha256(
                            payload.encode("utf-8")).hexdigest()}

            # Genuine receipt, bound to this payload: integrity only.
            integrity = replay_receipts.validate_live(
                PAYLOAD, iff, receipt, lenv)
            out = account(evidence=[integrity], relation=iff,
                          certificates=[cert(PAYLOAD)])
            self.assertIsNone(out["verified_mathematical_consolidation"])
            self.assertEqual(out["consolidation_status"],
                             "archive-verification-unavailable")
            # F02 negative controls, all with genuine receipts.
            # (1) genuine receipt for an unrelated declaration pair:
            # A.S/B.T says nothing about an archive consolidating X/Y.
            unrelated_pair_archive = '{"consolidates":["X.p","Y.q"]}'
            r1 = replay_receipts.mint_replay_receipt(
                unrelated_pair_archive, pair, LeanEnv(
                    imports=("Good",), lean_path=(str(root),),
                    workdir=root / "c1"))
            i1 = replay_receipts.validate_live(
                unrelated_pair_archive, iff, r1, lenv)
            # (2) genuine receipt associated with an unrelated archive.
            with self.assertRaises(CheckerValidationRefused):
                replay_receipts.validate_live("unrelated archive", iff,
                                              receipt, lenv)
            # (3) one-node mutation, archive and receipt digests recomputed.
            mutated = PAYLOAD.replace("bytes", "bytez")
            r3 = rr.seal(dict(receipt, payload_sha256=hashlib.sha256(
                mutated.encode("utf-8")).hexdigest()))
            i3 = replay_receipts.validate_live(mutated, iff, r3, lenv)
            # (4) archive with one verified and one unverified transformation.
            two = '{"transformations":["A.S~B.T","C.u~D.v"]}'
            r4 = replay_receipts.mint_replay_receipt(two, pair, LeanEnv(
                imports=("Good",), lean_path=(str(root),),
                workdir=root / "c4"))
            i4 = replay_receipts.validate_live(two, iff, r4, lenv)
            for payload, item in ((unrelated_pair_archive, i1),
                                  (mutated, i3), (two, i4)):
                with self.subTest(payload=payload):
                    res = account(evidence=[item], relation=iff,
                                  certificates=[cert(payload)])
                    self.assertIsNone(
                        res["verified_mathematical_consolidation"])
                    self.assertEqual(res["consolidation_status"],
                                     "archive-verification-unavailable")
            # Specialized agreement never mints.
            lenv2 = LeanEnv(imports=("Good",), lean_path=(str(root),),
                            workdir=root / "checks2")
            special = CandidatePair("A.S", "B.T", checks=(CheckSpec(
                kind="iff", statement="A.S 0 ↔ B.T 0",
                proof_term="Iff.rfl.trans eq_comm"),))
            with self.assertRaises(rr.ReceiptRefused) as ctx:
                replay_receipts.mint_replay_receipt(PAYLOAD, special, lenv2)
            # Kernel-checked but only a specialization: not promoted.
            self.assertEqual(ctx.exception.code,
                             "replay-receipt-not-kernel-checked")
            self.assertIn("specialized-agreement", ctx.exception.detail)


if __name__ == "__main__":
    unittest.main()
