import Mathlib.Tactic.FinCases
import number_theory.catalan.finite_matrices.FixedCanonicalModularForm
import number_theory.catalan.finite_matrices.FixedLiteralBaseRelationsRows0To1

namespace OAI

section

noncomputable section
namespace InternalCatalan

theorem fixedIntegerBaseCanonical_mod_row_28 (k : Fin 48) :
    (fixedIntegerBaseCanonical (28 : Fin 49) k : ZMod 101) =
      fixedLiteralBaseMod (28 : Fin 49) k := by
  rw [fixedIntegerBaseCanonical_mod_coefficients]
  revert k
  decide +kernel

end InternalCatalan

end

end

end OAI
