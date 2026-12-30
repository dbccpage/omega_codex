import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddingLemmaBox
import Gln.GaussianModel.RankTwo.Descent.Frames.AuxiliarySystemExtension
import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddedSubsystems
import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.RankTwo.BaseChange.Existence
import Gln.GaussianModel.RankTwo.GenericSurface.OverGroundField

noncomputable section
namespace RankTwoForms.GenericSurface
open GaussianFoundations GaussianFoundations.Galois Maass Filter
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin k) {z : ℝ}

theorem eventually_pads {P : Sys Ω × ℝ → Prop} : (∀ᶠ p in S.variety.pads z, P p) ↔ ∃ t, ∃ ε > 0, ∀ T κ, Descent.IsPad S t z ε T κ → P (T, κ) := by
  have e (t ε T κ) : S.variety.IsPad t z ε T κ ↔ Descent.IsPad S t z ε T κ := ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
  simp only [Variety.eventually_pads, e]

theorem exists_toMap : ∃ e : Change S.variety (S.surf.map f).V, ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), e X = Fun.map f (S.toFun X) := by
  obtain ⟨e, h⟩ := S.surf.isChange f
  exact ⟨e.comp S.toSurf, fun _ _ X => (e.comp_apply _ trivial).trans (by rw [h]; rfl)⟩

@[irreducible] def toMap : Change S.variety (S.surf.map f).V := (S.exists_toMap f).choose

@[simp] theorem toMap_sys (N A : Ω.Sub Unit) : (S.toMap f).sys (Maass.sys N A) = Maass.sys (Fun.map f (S.toFun N)) (Fun.map f (S.toFun A)) := by
  unfold toMap
  exact (Sys.map_sys _ trivial trivial).trans (congrArg₂ _ ((S.exists_toMap f).choose_spec _ N) ((S.exists_toMap f).choose_spec _ A))

end RankTwoForms.GenericSurface
