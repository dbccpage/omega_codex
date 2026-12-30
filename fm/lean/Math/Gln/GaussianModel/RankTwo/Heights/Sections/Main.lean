import Gln.GaussianModel.RankTwo.Heights.Sections.Square.Main
import Gln.GaussianModel.RankTwo.Heights.Sections.ReductionToSquare
import Gln.GaussianModel.RankTwo.Heights.Sections.NeutralBases

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Square ValuedField

variable {s₀ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields s₀ L} {Θ : Integers.Theta L} {Q : Square Θ}
  [Q.Crossings] [Q.Reciprocity] [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y}
  {j : SitedFieldEmbedding S.const.lin E} {unit : ℝ}

theorem Ground.sections (𝒢 : Ground Q R j) (pos : 0 < unit) (𝓛 : Legs S j) (lo : 𝓛.lo = 0) (hi : 𝓛.hi = 1) (e : 𝓛.toSizes = 𝒢.toSizes)
    (t : ∀ u θ (A B : Posn → L.Sub Unit), Q.IsFn₂ A → Q.IsFn₂ B → 0 < θ →
      excMod (θ * unit) (𝓛.emb u (𝒢.germ A)) (𝓛.emb u (𝒢.germ B)) = Q.taylor θ (principalPosition u) (mirror Θ A) (mirror Θ B)) : ∃ C, 𝓛.Sections C ∧ 𝓛.HasBases :=
  have ⟨_, h⟩ := 𝒢.rawSections pos 𝓛 lo hi e t
  ⟨_, h.sections, h.sections.hasBases⟩

end RankTwoForms.Heights
