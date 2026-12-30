"""Phase 02 final closure: replay promotion fails closed on unvalidated
export evidence (ALEPHIR_REFACTOR_002, review of 2d559ba8, item 3).

AuthorityEffect: None.

End-to-end ``verify_pairs`` runs on a compiled module.  The positive control
promotes with three censuses.  With the export receipt made invalid, or a
declaration record made malformed, the kernel-checked evidence is kept but
nothing is promoted (an assertion on ``census_level`` alone would not catch
promotion from unvalidated records).

Run:  python3 -m unittest tests.test_verify_replay_export_gate_phase02 -v
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.infrastructure import verify_replay  # noqa: E402
from aleph_ir.infrastructure.export_ir_exe import ExporterUnavailable, locate_native_exporter  # noqa: E402
from aleph_ir.infrastructure.export_provenance import ReceiptCheck  # noqa: E402
from aleph_ir.infrastructure.verify_common import CandidatePair, CheckSpec, LeanEnv  # noqa: E402

GOOD = """
namespace A
def S (n : Nat) : Prop := n = 0
end A
namespace B
def T (n : Nat) : Prop := 0 = n
end B
"""


def available():
    try:
        locate_native_exporter()
        return Path(LeanEnv().resolved_lean()).exists()
    except (RuntimeError, ExporterUnavailable):
        return False


@unittest.skipUnless(available(), "needs lean and the native aleph-export-ir")
class ReplayExportGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.root = Path(cls.tmp.name)
        lean = LeanEnv().resolved_lean()
        env = dict(LeanEnv(lean_path=(str(cls.root),)).subprocess_env())
        (cls.root / "Good.lean").write_text(GOOD, encoding="utf-8")
        proc = subprocess.run([lean, "-o", "Good.olean", "Good.lean"], cwd=cls.root,
                              env=env, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            raise RuntimeError(proc.stdout + proc.stderr)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_pair(self, tag):
        env = LeanEnv(imports=("Good",), lean_path=(str(self.root),),
                      workdir=self.root / f"checks-{tag}")
        pair = CandidatePair("A.S", "B.T", checks=(CheckSpec(
            kind="iff", statement="∀ x, A.S x ↔ B.T x", proof_term="fun x => eq_comm"),))
        return verify_replay.verify_pairs([pair], env=env).rows[0]

    def assert_kernel_evidence_kept_but_not_promoted(self, row):
        self.assertFalse(row["edge_promoted"], row)
        self.assertFalse(row["unconditional_edge_promoted"], row)
        attempt = row["attempts"][0]
        self.assertTrue(attempt["kernel_checked"], attempt)
        self.assertTrue(attempt["policy_checked"], attempt)
        self.assertFalse(attempt["edge_promoted"], attempt)

    def test_positive_control_promotes_with_three_censuses(self):
        row = self.run_pair("good")
        self.assertTrue(row["edge_promoted"], row)
        self.assertEqual(row["class"], "proved-logical-iff", row)
        self.assertEqual(row["axiom_census_level"], verify_replay.THREE_CENSUS, row)

    def test_invalid_receipt_blocks_promotion(self):
        bad = ReceiptCheck(problems=["artifact_digest injected mismatch"])
        with mock.patch.object(verify_replay, "validate_receipt", return_value=bad):
            row = self.run_pair("badreceipt")
        self.assert_kernel_evidence_kept_but_not_promoted(row)
        self.assertNotEqual(row["axiom_census_level"], verify_replay.THREE_CENSUS)

    def test_malformed_record_blocks_promotion(self):
        real = verify_replay.check_record_schema

        def corrupt(record):
            if record.get("name", "").startswith("AlephIRCheck."):
                raise verify_replay.UnsupportedRecordAuthority("injected malformed record")
            return real(record)

        with mock.patch.object(verify_replay, "check_record_schema", side_effect=corrupt):
            row = self.run_pair("badrecord")
        self.assert_kernel_evidence_kept_but_not_promoted(row)


if __name__ == "__main__":
    unittest.main()
