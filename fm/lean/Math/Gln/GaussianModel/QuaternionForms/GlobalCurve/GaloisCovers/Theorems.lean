import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.Covers
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.Crossing
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Main
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Main
import Gln.GaussianModel.Foundations.Integers.Main

namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent
variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Integers.Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {L : Type} [CField L]
  {φ : OpsIn L Λ} {α : Translations L Z}

theorem OpsIn.PresentsCover.globalCurve (p : φ.PresentsCover N α) :
    ∃ (Λ' : Lin) (_ : World Λ') (R : Integers.Realisation N Λ') (κ : MeasureTheory.Measure Z),
      R.curve.square.energy.Crosses κ ∧ Nonempty (GlobalCurve α κ) := by
  obtain ⟨Λ', _, R, κ, c, ⟨T⟩⟩ := p.exists_rules
  exact ⟨Λ', _, R, κ, c, ⟨T.ideals, c.one, c.finite, T.nonempty_chart c.finite (Global.World.crosses_ne_zero c)⟩⟩

end QuaternionForms
