import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.GoodPlaces
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.RepresentationPurity
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.LocalExistence

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem weightMonodromyAtP_of (cris : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (EtaleCohomologyTheory.W ℓ).Cris)
    (ring : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ β, ReciprocityAllWeights.LocalGlobalCompatibility.IsFromFontaine (ℓ := ℓ) β) : WeightMonodromyAtP :=
  ⟨existenceIsLocal, atGoodPlaces_of cris ring, fun eleven => ⟨eachIsPure eleven, fun del k _ X f d hf ℓ _ i r ρ h =>
    eachIsPure eleven k ℓ r i ρ (h.continuous hf.sp) (del k X f d hf ℓ i r ρ h)⟩⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
