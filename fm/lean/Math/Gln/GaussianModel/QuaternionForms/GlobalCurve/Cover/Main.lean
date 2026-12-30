import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.HiddenLength.Main
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Jets.Main
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Triangle.Main
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Crossing.Main

namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent Global.Export
variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Integers.Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {L : Type} [CField L]
  {φ : OpsIn L Λ} {α : Translations L Z}

noncomputable def Global.Export.Model.rules (M : Model N) (p : φ.PresentsCover N α) {κ} (k : M.curve.square.energy.Crosses κ) : Global.Rules α κ where
  T := M.kernels p
  finite := M.rules_finite p
  hidden := M.rules_hidden p
  symmetric := M.rules_symmetric p
  triangle := M.rules_triangle p
  binomial := M.rules_binomial p
  linear := M.rules_linear p
  thin := M.rules_thin p
  wide P _ := M.rules_wide p P
  sylvester P _ := M.rules_sylvester p P
  crossing_of := M.rules_crossing p k

theorem OpsIn.PresentsCover.exists_rules (p : φ.PresentsCover N α) :
    ∃ (Λ' : Lin) (_ : World Λ') (R : Integers.Realisation N Λ') (κ : MeasureTheory.Measure Z),
      R.curve.square.energy.Crosses κ ∧ Nonempty (Global.Rules α κ) :=
  let ⟨M⟩ := nonempty_model N
  ⟨M.Λ', _, M.R, _, M.curve.crosses_total, ⟨M.rules p M.curve.crosses_total⟩⟩

end QuaternionForms
