"""ALEPHIR_REFACTOR_004: receipt-bound ``checker_validate_replay``.

AuthorityEffect: None.

Unit cases use the shared receipt cases file
(tests/fixtures/replay_receipt_v1/cases.json), which the Rust accounting
unit test reads too, so both validators are held to the same codes.  The
live case mints a receipt from a real hardened ``verify_pairs`` run on a
compiled module and feeds it through the account.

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
    CheckerValidatedReplay, CheckerValidationRefused,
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

    def test_valid_receipt_verifies_account(self):
        receipt = rr.seal(good_body())
        validated = checker_validate_replay(
            PAYLOAD, RELATION, receipt, observed_toolchain=TOOLCHAIN)
        out = account(evidence=[validated])
        self.assertIs(out["verified_mathematical_consolidation"], True)
        self.assertEqual(out["consolidation_status"], "verified-relation")
        self.assertEqual(out["replay_evidence_class"], "checker-validated")
        cert_bytes = len(PAYLOAD.encode("utf-8"))
        self.assertEqual(out["certificate_cost"], cert_bytes)
        self.assertEqual(out["consolidation_ratio_exact"],
                         [100, 10 + 5 + 3 + cert_bytes + 2])
        # A missing cost leaves the ratio unmeasured, never guessed.
        partial = account(evidence=[validated], residual_cost=None)
        self.assertIs(partial["verified_mathematical_consolidation"], True)
        self.assertIsNone(partial["consolidation_ratio_exact"])
        self.assertEqual(partial["consolidation_ratio"], "unmeasured")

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
        # Receipt for another relation than the one requested.
        with self.assertRaises(CheckerValidationRefused):
            checker_validate_replay(PAYLOAD, "logical equivalence",
                                    rr.seal(good_body()),
                                    observed_toolchain=TOOLCHAIN)

    def test_hand_built_wrapper_confers_nothing(self):
        # Forged wrapper whose receipt is for a different payload / toolchain.
        receipt = rr.seal(good_body())
        forged = CheckerValidatedReplay(
            payload_sha256=PAYLOAD_SHA, relation=RELATION,
            observed_toolchain="Lean (version 9.9.9)",
            receipt_json=rr.canonical_bytes(receipt).decode("utf-8"),
            receipt_sha256=receipt["receipt_sha256"])
        out = account(evidence=[forged])
        self.assertIsNone(out["verified_mathematical_consolidation"])
        self.assertEqual(out["consolidation_status"],
                         "malformed-replay-evidence")
        # Validated evidence for another payload does not apply.
        validated = checker_validate_replay(
            PAYLOAD, RELATION, receipt, observed_toolchain=TOOLCHAIN)
        other = account(cert_payload="another archive", evidence=[validated])
        self.assertIsNone(other["verified_mathematical_consolidation"])
        self.assertEqual(other["consolidation_status"],
                         "replay-evidence-unbound")

    def test_hard_refusals_beat_receipt(self):
        validated = checker_validate_replay(
            PAYLOAD, RELATION, rr.seal(good_body()),
            observed_toolchain=TOOLCHAIN)
        cert = {"payload": PAYLOAD, "digest": PAYLOAD_SHA,
                "relation": RELATION, "axioms": ["sorryAx"]}
        out = account(evidence=[validated], certificates=[cert])
        self.assertEqual(out["consolidation_status"], "sorryAx")
        self.assertIsNone(out["verified_mathematical_consolidation"])
        # One unverified certificate makes the whole account unverified.
        second = {"payload": "x", "relation": RELATION,
                  "digest": hashlib.sha256(b"x").hexdigest()}
        good = {"payload": PAYLOAD, "digest": PAYLOAD_SHA,
                "relation": RELATION}
        mixed = account(evidence=[validated], certificates=[good, second])
        self.assertEqual(mixed["consolidation_status"],
                         "replay-evidence-unbound")
        self.assertIsNone(mixed["verified_mathematical_consolidation"])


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
            validated = replay_receipts.validate_live(
                PAYLOAD, "logical equivalence", receipt, lenv)
            out = account(evidence=[validated], relation="logical equivalence",
                          certificates=[{"payload": PAYLOAD,
                                         "digest": PAYLOAD_SHA,
                                         "relation": "logical equivalence"}])
            self.assertIs(out["verified_mathematical_consolidation"], True)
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
