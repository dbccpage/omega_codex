import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.CrystallineComparison
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.ExtendedMatrices
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.CrystallineFrame
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.SemistableOfCrystalline

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem atGoodPlaces_of (cris : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (EtaleCohomologyTheory.W ℓ).Cris)
    (ring : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ β, ReciprocityAllWeights.LocalGlobalCompatibility.IsFromFontaine (ℓ := ℓ) β) : AtGoodPlaces := by
  intro k _ X f d hf ℓ _ i r ρ h v above good
  obtain ⟨β, hβ⟩ := ring ℓ
  exact Join.isPotentiallySemistable_of_crys hβ above fun _ along => h.exists_crys (cris ℓ) hf.sp good along

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
