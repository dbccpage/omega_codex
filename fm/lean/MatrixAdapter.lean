import PhaseKernels.QiMatrixCayley
import WitnessedDifference.FiniteStateEffectReadout
namespace SpineBridge24
open WitnessedDifference.FiniteHermitianization
def pack (A : PhaseKernels.QiMatrixCayley.QiMat 2) : WitnessedDifference.FiniteStateEffectReadout.GMatrix2 := ⟨A 0 0, A 0 1, A 1 0, A 1 1⟩
def unpack (B : WitnessedDifference.FiniteStateEffectReadout.GMatrix2) : PhaseKernels.QiMatrixCayley.QiMat 2 :=
  fun i j => if i.val = 0 then (if j.val = 0 then B.a00 else B.a01)
             else (if j.val = 0 then B.a10 else B.a11)
theorem pack_unpack (B : WitnessedDifference.FiniteStateEffectReadout.GMatrix2) : pack (unpack B) = B := by cases B; rfl
theorem unpack_pack (A : PhaseKernels.QiMatrixCayley.QiMat 2) : unpack (pack A) = A := by
  funext i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rfl
theorem pack_add (A B : PhaseKernels.QiMatrixCayley.QiMat 2) : pack (PhaseKernels.QiMatrixCayley.madd A B) = WitnessedDifference.FiniteStateEffectReadout.madd (pack A) (pack B) := rfl
theorem pack_one : pack (PhaseKernels.QiMatrixCayley.mone 2) = WitnessedDifference.FiniteStateEffectReadout.midentity := rfl
theorem pack_star (A : PhaseKernels.QiMatrixCayley.QiMat 2) : pack (PhaseKernels.QiMatrixCayley.mstar A) = WitnessedDifference.FiniteStateEffectReadout.mdagger (pack A) := rfl
theorem pack_mul (A B : PhaseKernels.QiMatrixCayley.QiMat 2) : pack (PhaseKernels.QiMatrixCayley.mmul A B) = WitnessedDifference.FiniteStateEffectReadout.mmul (pack A) (pack B) := by
  apply WitnessedDifference.FiniteStateEffectReadout.matrix_ext <;> simp [pack, PhaseKernels.QiMatrixCayley.mmul, PhaseKernels.QiMatrixCayley.sumFin, WitnessedDifference.FiniteStateEffectReadout.mmul, PhaseKernels.QiMatrixCayley.gzero_add]
theorem pack_trace (A : PhaseKernels.QiMatrixCayley.QiMat 2) : WitnessedDifference.FiniteStateEffectReadout.mtrace (pack A) = gadd (A 0 0) (A 1 1) := rfl
#print axioms pack_unpack
#print axioms unpack_pack
#print axioms pack_add
#print axioms pack_one
#print axioms pack_star
#print axioms pack_mul
#print axioms pack_trace
end SpineBridge24