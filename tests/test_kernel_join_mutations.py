"""Statement mutations of KernelJoin that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports WitnessedDifference.ObserverResolution, resolved through LEAN_PATH
from the built library.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/KernelJoin.lean"

MUTATIONS = {
    "M1_finest_drops_second_kernel": [
        "def CommonInvariant {Q : Type} (O P R : Observer Q) : Prop :=\n  KernelLe O R ∧ KernelLe P R",
        "def CommonInvariant {Q : Type} (O P R : Observer Q) : Prop :=\n  KernelLe O R"
    ],
    "M2_join_loses_right_kernel": [
        "  | ofRight {x y : Q} : P.map x = P.map y → Join O P x y\n",
        "  | ofRight {x y : Q} : O.map x = O.map y → Join O P x y\n"
    ],
    "M3_join_loses_transitivity": [
        "  | trans {x y z : Q} : Join O P x y → Join O P y z → Join O P x z\n",
        "  | trans {x y z : Q} : Join O P x y → Join O P y z → Join O P x y\n"
    ],
    "M4_lub_reverse_direction": [
        "      (KernelLe O R ∧ KernelLe P R) ↔ KernelLe (joinObserver O P) R := by",
        "      (KernelLe O R ∧ KernelLe P R) ↔ KernelLe R (joinObserver O P) := by"
    ],
    "M5_nonconstant_iff_total": [
        "    ∃ x y : Q, ¬ Join O P x y := by\n  constructor",
        "    ∀ x y : Q, ¬ Join O P x y := by\n  constructor"
    ],
    "M6_bool_one_sided": [
        "(hO : O.map false ≠ O.map true) (hP : P.map false ≠ P.map true) :\n    SameKernel O P",
        "(hO : O.map false ≠ O.map true) :\n    SameKernel O P"
    ],
    "M7_r3B_becomes_r3A": [
        "def r3B : Fin 3 → Bool\n  | 0 => true\n  | 1 => false\n  | 2 => false",
        "def r3B : Fin 3 → Bool\n  | 0 => false\n  | 1 => false\n  | 2 => true"
    ],
    "M8_misaligned_is_aligned": [
        "⟨Fin 2 × Fin 2, fun s => (halfObs.map s, parityObs.map (swap12 s))⟩",
        "⟨Fin 2 × Fin 2, fun s => (halfObs.map s, parityObs.map s)⟩"
    ],
    "M9_swap_not_a_transposition": [
        "def swap12 : Fin 4 → Fin 4\n  | 0 => 0\n  | 1 => 2\n  | 2 => 1\n  | 3 => 3",
        "def swap12 : Fin 4 → Fin 4\n  | 0 => 0\n  | 1 => 1\n  | 2 => 2\n  | 3 => 3"
    ],
    "M10_identifiable_left_claim_positive": [
        "theorem kernel_le_not_identifiable_from_left_alone :\n    ¬ ∃ d",
        "theorem kernel_le_not_identifiable_from_left_alone :\n    ∃ d"
    ],
    "M11_misaligned_tau_is_identity": [
        "          (∀ s, ∃ t, tau t = s) →\n",
        "          tau = id →\n"
    ],
    "M12_decision_function_wrong_direction": [
        "  decide (∀ x y : Fin 3, A x = A y → B x = B y)",
        "  decide (∀ x y : Fin 3, B x = B y → A x = A y)"
    ],
    "M13_fixture_le_false": [
        "theorem r3A_le_r3A : KernelLe (readout r3A) (readout r3A) := by",
        "theorem r3A_le_r3A : KernelLe (readout r3A) (readout r3B) := by"
    ],
    "M14_aligned_pair_recovers_wrong_side": [
        "    KernelLe (pairObserver QB QA) QA :=",
        "    KernelLe QA (pairObserver QB QA) :="
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class KernelJoinMutationTests(unittest.TestCase):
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
            path = tmp / "KernelJoinMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
