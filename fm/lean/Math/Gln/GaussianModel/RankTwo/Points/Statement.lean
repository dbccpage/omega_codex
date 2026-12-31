import Gln.GaussianModel.RankTwo.Points.Legs.ScalingInvariantBalance
import Gln.GaussianModel.RankTwo.Points.FarLegs

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (F : Far W) (R : S.Realises Y) (f : SitedFieldEmbedding S.const.lin F.K)

structure Far.IsGood : Prop where
  embeds : F.Embeds R f
  generic : (F.sample R f).IsGeneric F.w
  law {φ : Lattices.Lat → ℝ} : Measurable φ → Bdd φ → (F.w fun z => φ (F.plane z)) = ∫ Λ, φ Λ
  separate : (F.sample R f).Separates F.w F.plane
  poised : (F.sample R f).Poised F.w
  ruled : (F.sample R f).Ruled F.w

variable {F R f} in
abbrev Far.IsGood.quadrics (h : F.IsGood R f) : Quadrics S f := ⟨F.sample R f, F.w, h.generic, F.plane, h.law, h.separate, h.poised.balanced, h.ruled⟩

def HasQuadrics : Prop := ∀ᶠ F in typicalFar W, ∃ f, F.IsGood R f

end RankTwoForms.Points
