import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.MapsOverFrobenius
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Comparison

namespace ReciprocityAllWeights.LocalGlobalCompatibility

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem exists_toFontaine : ∃ α, IsToFontaine (ℓ := ℓ) α :=
  let ⟨_, dense, comm⟩ := FontaineMazurTheory.Automorphy.CMFields.Comparison.exists_isDense ℓ
  (Ring.exists_isTilt dense comm).elim fun _ h => h.exists_to

theorem exists_fromFontaine : ∃ β, IsFromFontaine (ℓ := ℓ) β :=
  let ⟨_, dense, comm⟩ := FontaineMazurTheory.Automorphy.CMFields.Comparison.exists_isDense ℓ
  (Ring.exists_isTilt dense comm).elim fun _ h => h.exists_from

end ReciprocityAllWeights.LocalGlobalCompatibility
