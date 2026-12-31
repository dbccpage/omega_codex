import Gln.GaussianModel.RankTwo.GenericSurface.Entropy.Main
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.Presurface
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Main

namespace RankTwoForms.Planes
open GaussianFoundations GaussianFoundations.Galois Maass Generic

variable {τ : Scale} {L : Lin} [World L] [HasCopies L] {W : AllFields τ L} (Y : Coordinate W)

theorem Coordinate.exists_members : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (S : Members Ω), Nonempty (S.Realises Y) :=
  let ⟨Ω, a, b, ⟨M⟩⟩ := exists_model Y.hasLimits
  ⟨Ω, a, b, M.exists_members Y.hasLimits⟩

omit [HasCopies L] in
theorem Coordinate.exists_presurface {Ω : Lin} [Tensor Ω] {S : Members Ω} (R : S.Realises Y) (h : Y.HasDegree)
    (deg : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, S.Formula X → ∃ d, R.HasDegree X d) :
    ∃ (t : ℝ) (p : 0 < t) (T : Presurface Ω), Nonempty (T.Realises (Y.rescale p)) := by
  obtain ⟨d, e⟩ := deg S.formula_coord
  have := degree_pos R h e
  have p : 0 < 1 / 2 / d := by positivity
  exact ⟨_, p, Generic.exists_presurface (R.rescale p) (hasLimits _) (Rules.late _) (Rules.hasEntropy _) (fun f => (deg f).elim fun _ h => ⟨_, h.rescale p⟩)
    (by simpa only [div_mul_cancel₀ _ this.ne'] using e.rescale p)⟩

end RankTwoForms.Planes
