"""Statement mutations of AuthorizationMachines that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests. The
module imports nothing beyond Lean core.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/AuthorizationMachines.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_step_halted_iff_stuck": [
        "    step machine configuration = .halted ↔ DeclaredHalt machine configuration := by",
        "    step machine configuration = .stuck ↔ DeclaredHalt machine configuration := by"
    ],
    "M2_execute_zero_fuel_swaps_halt": [
        "    | true => .halted\n    | false => .fuelExhausted configuration",
        "    | true => .fuelExhausted configuration\n    | false => .halted"
    ],
    "M3_decoder_swaps_symbols": [
        "            some (Rule.mk state scanned nextState written move :: rules)",
        "            some (Rule.mk state written nextState scanned move :: rules)"
    ],
    "M4_decoder_accepts_truncated_frame": [
        "move :: rules)\n  | _ => none",
        "move :: rules)\n  | _ => some []"
    ],
    "M5_move_decoder_accepts_tag_3": [
        "  | 2 => some .stay\n  | _ => none",
        "  | 2 => some .stay\n  | 3 => some .stay\n  | _ => none"
    ],
    "M6_policy_leave_all_open_accepts": [
        "def leaveAllOpen : TerminalPolicy where\n  decide := fun _ => false",
        "def leaveAllOpen : TerminalPolicy where\n  decide := fun _ => true"
    ],
    "M7_content_contract_accepts_marked": [
        "  | .marked => false\n\nstructure TerminalPolicy",
        "  | .marked => true\n\nstructure TerminalPolicy"
    ],
    "M8_transition_marked_stays_marked": [
        "  | .runningMarked => { outcome := .advance, next := .runningBlank }",
        "  | .runningMarked => { outcome := .advance, next := .runningMarked }"
    ],
    "M9_transition_halted_marked_reports_halt": [
        "  | .haltedMarked => { outcome := .stay, next := .haltedBlank }",
        "  | .haltedMarked => { outcome := .halt, next := .haltedBlank }"
    ],
    "M10_replay_skips_binding_check": [
        "  if observed = receipt.boundSubmission then",
        "  if True then"
    ],
    "M11_binding_reads_self_pass": [
        "    (submission.claimedContractVersion == root.contractVersion)\n",
        "    (submission.claimedContractVersion == root.contractVersion) && !submission.selfPass\n"
    ],
    "M12_execute_halted_weakens_hypothesis": [
        "    (halted : DeclaredHalt machine configuration) :\n    execute machine fuel configuration = .halted := by",
        "    (halted : True) :\n    execute machine fuel configuration = .halted := by"
    ],
    "M13_encoded_length_off_by_one": [
        "    (encodeMachine machine).length = 5 * machine.rules.length + 1 := by",
        "    (encodeMachine machine).length = 5 * machine.rules.length := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class AuthorizationMachinesMutationTests(unittest.TestCase):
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
            path = tmp / "AuthorizationMachinesMutant.lean"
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
