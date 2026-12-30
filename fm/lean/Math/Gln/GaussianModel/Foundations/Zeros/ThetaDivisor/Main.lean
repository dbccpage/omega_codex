import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.Theta
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.Factors

namespace GaussianFoundations.Zeros

theorem thetaNonneg {Z : Flow} {L : Lin} [World L] (C : Rules.Square L Z) [C.Wide] [C.Subadditive] [C.Flat] {τ : (Z → ℝ) → ℝ}
    (t : IsTrace τ) (m : HasMargins τ) (h : ∀ A ∈ flowTestFunctions Z, 0 ≤ A → C.Fin A ∧ C.E A = traceSq τ A) : ThetaNonneg τ :=
  (ThetaDivisorTraces.exists_pointEnsembleRules (C := C) ⟨τ, t, m⟩ fun A => h A A.mem).elim ThetaDivisorTraces.PointEnsembleRules.thetaNonneg

end GaussianFoundations.Zeros
