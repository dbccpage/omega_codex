"""Statement mutations of Computation.DiagonalHalting that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false or loses the hypothesis it needs. A mutation that still
compiles means the theorem did not carry the content it claims. Gated like the other
real-Lean mutation tests. The module imports Computation.Rewriting and
WitnessedDifference.DiagonalFlip, resolved through LEAN_PATH, so the library build must
exist first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/DiagonalHalting.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    # False by rowSystem: the identity flip leaves {id} closed and fun _ c => c decides.
    "M1_pair_closure_identity_flip": [
        "      allowed (diagFlip (fun b => !b) (fun e c => D e (S.quote c)))) :\n    ¬ ∃ D, allowedPair D ∧ QuotedDecides S D := by",
        "      allowed (diagFlip (fun b => b) (fun e c => D e (S.quote c)))) :\n    ¬ ∃ D, allowedPair D ∧ QuotedDecides S D := by"
    ],
    # False by rowSystem: {id} is closed under the identity, Realises holds, id decides.
    "M2_self_closure_identity": [
        "    (hreal : Realises S allowed) (hneg : ∀ d, allowed d → allowed (fun c => !(d c))) :\n    NoTotalDecider allowed (SelfHalts S) :=",
        "    (hreal : Realises S allowed) (hneg : ∀ d, allowed d → allowed (fun c => d c)) :\n    NoTotalDecider allowed (SelfHalts S) :="
    ],
    # False: with halts := False the one-sided premise holds, const false decides, full class.
    "M3_realises_one_sided": [
        "  ∀ g, allowed g → ∃ e, ∀ c, S.halts e (S.quote c) ↔ g c = true",
        "  ∀ g, allowed g → ∃ e, ∀ c, S.halts e (S.quote c) → g c = true"
    ],
    # False by transport_needs_closure_fixture: reversed closure holds vacuously there.
    "M5_transport_closure_reversed": [
        "    (hclos : ∀ a, allowedX a → allowedH (fun x => a (m x)))\n    (hno : NoTotalDecider allowedH h)",
        "    (hclos : ∀ a, allowedH (fun x => a (m x)) → allowedX a)\n    (hno : NoTotalDecider allowedH h)"
    ],
    # False by transport_needs_iff_fixture: h b := b = true implies valid := True.
    "M6_transport_iff_one_direction": [
        "    (hm : ∀ x, h x ↔ valid (m x))\n    (allowedH : (H → Bool) → Prop) (allowedX : (X → Bool) → Prop)\n    (hclos : ∀ a, allowedX a → allowedH (fun x => a (m x)))\n    (hno",
        "    (hm : ∀ x, h x → valid (m x))\n    (allowedH : (H → Bool) → Prop) (allowedX : (X → Bool) → Prop)\n    (hclos : ∀ a, allowedX a → allowedH (fun x => a (m x)))\n    (hno"
    ],
    "M7_outside_class_decider_wrong": [
        "Decides (SelfHalts boolSystem) (fun e : Bool => !e)",
        "Decides (SelfHalts boolSystem) (fun e : Bool => e)"
    ],
    "M8_loop_decider_negated": [
        "Decides (NFReach loopRules) (fun w => w.isEmpty)",
        "Decides (NFReach loopRules) (fun w => !w.isEmpty)"
    ],
    # False: the class {fun _ => true} is realised by the only code.
    "M9_unit_not_realises_wrong_class": [
        "    ¬ Realises unitSystem (fun g => g = fun _ => false) := by",
        "    ¬ Realises unitSystem (fun g => g = fun _ => true) := by"
    ],
    # False: [()] only loops, so NFReach [()] fails.
    "M10_loop_nfreach_wrong_word": [
        "theorem loop_nfReach_iff (w : List Unit) : NFReach loopRules w ↔ w = [] := by",
        "theorem loop_nfReach_iff (w : List Unit) : NFReach loopRules w ↔ w = [()] := by"
    ],
    # False: swapped start words break the simulation iff.
    "M11_start_words_swapped": [
        "def boolStart (e : Bool) : List Unit := if e then [()] else []",
        "def boolStart (e : Bool) : List Unit := if e then [] else [()]"
    ],
    # False: boolSystem, constant code deciders, loopRules, full word class (reversed closure
    # holds), and fun w => w.isEmpty decides NFReach.
    "M12_start_map_closure_reversed": [
        "(∀ a, allowedW a → allowed (fun e => a (s e)))",
        "(∀ a, allowed (fun e => a (s e)) → allowedW a)"
    ],
    "M13_row_decider_negated": [
        "theorem row_system_decided : Decides (SelfHalts rowSystem) (fun c : Bool => c) :=",
        "theorem row_system_decided : Decides (SelfHalts rowSystem) (fun c : Bool => !c) :="
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class DiagonalHaltingMutationTests(unittest.TestCase):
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
            path = tmp / "DiagonalHaltingMutant.lean"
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
