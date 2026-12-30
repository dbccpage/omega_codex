import Gln.Results.Clauses.LFunctions.LanglandsLifts.Steps
import Gln.Results.Clauses.LFunctions.RankinSelberg.ArchimedeanParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex

namespace MainClauses.ArithmeticGeometry.Lift

theorem s_inf : St_inf := by
  intro m χ
  have c : ∀ φ φ', IsComplexWeilSum χ φ → IsComplexWeilSum χ φ' → φ = φ' := fun φ φ' h h' => Arch.complex_parameter_eq_of_character_eq φ φ' fun u => (h.2 u).symm.trans (h'.2 u)
  refine ⟨c, fun J φ φ' h h' => Arch.parR_ext φ φ' (c _ _ h.1 h'.1) fun s => ?_⟩
  have := (h.2 (Units.mk0 _ (exp_ne_zero (s : ℂ)))).symm.trans (h'.2 _)
  simpa only [Units.val_mk0, norm_exp_ofReal, LocalLanglandsTheory.Inf.norm_cpow, LocalLanglandsTheory.Inf.tR] using this

end MainClauses.ArithmeticGeometry.Lift
