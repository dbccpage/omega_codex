"""Statement mutations of AuthorizationBoundary that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false or weakens a hypothesis its proof needs to `True`. A mutation that
still compiles means the theorem did not carry the content it claims. Gated like the other
real-Lean mutation tests. The module imports ZeroEquivalence, resolved through LEAN_PATH,
so the library build must exist first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/AuthorizationBoundary.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_adequacy_drops_same_report": [
        "  ∀ left right, report left = report right → valid left = valid right",
        "  ∀ left right, valid left = valid right"
    ],
    "M2_acceptance_complete_weakens_rejection_sound": [
        "    (rejectionSound : RejectionSound valid terminalize)\n    (closed : TerminalClosed terminalize) :\n    AcceptanceComplete valid terminalize := by",
        "    (rejectionSound : True)\n    (closed : TerminalClosed terminalize) :\n    AcceptanceComplete valid terminalize := by"
    ],
    "M3_closed_theorem_weakens_closed": [
        "    (closed : TerminalClosed terminalize) : False := by\n  exact no_total_decider_blocks_sound_complete_authorization",
        "    (closed : True) : False := by\n  exact no_total_decider_blocks_sound_complete_authorization"
    ],
    "M4_acceptance_bit_reads_not_rejected": [
        "  fun proposal => terminalize proposal == .authorized",
        "  fun proposal => terminalize proposal != .rejected"
    ],
    "M5_bool_fixture_leaves_false_open": [
        "  | true => .authorized\n  | false => .rejected",
        "  | true => .authorized\n  | false => .unresolved"
    ],
    "M6_needs_acceptance_sound_wrong_witness": [
        "    let t : Bool → AuthorizationTerminal := fun _ => .authorized",
        "    let t : Bool → AuthorizationTerminal := fun _ => .rejected"
    ],
    "M7_separated_collapsed_constant_validity": [
        "  report := fun _ => ()\n  valid := fun bit => bit",
        "  report := fun _ => ()\n  valid := fun _ => true"
    ],
    "M8_site_independence_changes_validity": [
        "        source evaluator presentation.report presentation.valid) :=",
        "        source evaluator presentation.report (fun _ => true)) :="
    ],
    "M9_rejecting_extension_accepts": [
        "  valid := fun value => !value\n  terminal := fun _ => false",
        "  valid := fun value => !value\n  terminal := fun _ => true"
    ],
    "M10_quotient_iff_drops_zeroRel": [
        "      (∀ left right : α, ZeroRel K left right → valid left = valid right) :=\n  ⟨fun",
        "      (∀ left right : α, valid left = valid right) :=\n  ⟨fun"
    ],
    "M11_identity_report_wrong_decision": [
        "    FactorsThrough (fun proposal : Proposal => proposal) valid valid := by",
        "    FactorsThrough (fun proposal : Proposal => proposal) valid (fun _ => true) := by"
    ],
    "M12_converse_weakens_decides": [
        "    (decides : Decides valid (acceptanceBit terminalize)) :\n    AcceptanceSound",
        "    (decides : True) :\n    AcceptanceSound"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class AuthorizationBoundaryMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                result = self._compile(self.original.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "AuthorizationBoundaryMutant.lean"
            path.write_text(text, encoding="utf-8")
            try:
                return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                      capture_output=True, text=True, encoding="utf-8",
                                      timeout=MUTATION_TIMEOUT)
            except subprocess.TimeoutExpired:
                # A timeout is INCONCLUSIVE: it fails the test and is never counted as a killed mutant.
                raise AssertionError(f"INCONCLUSIVE: Lean did not finish within {MUTATION_TIMEOUT} s")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
