import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Main
import Gln.GaussianModel.RankTwo.GenericSurface.Degree.Main
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.Main
import Gln.GaussianModel.RankTwo.GenericSurface.OverGroundField

namespace RankTwoForms.Planes
open GaussianFoundations Maass

variable {τ : Scale} {L : Lin} [World L] [HasCopies L] {W : AllFields τ L}

theorem Coordinate.exists_genericSurface (Y : Coordinate W) (h : Y.HasDegree) :
    ∃ (t : ℝ) (p : 0 < t) (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (S : GenericSurface Ω), Nonempty (S.toPresurface.Realises (Y.rescale p)) := by
  obtain ⟨Ω, a, b, M, ⟨R⟩⟩ := Y.exists_members
  obtain ⟨t, p, T, r⟩ := Y.exists_presurface R h (R.exists_hasDegree Y.hasLimits)
  obtain ⟨S, rfl⟩ := T.exists_genericSurface
  exact ⟨t, p, Ω, a, b, S, r⟩

end RankTwoForms.Planes
