import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.WeilDeligneToFontaineRing
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.WeilDeligneOfFontaineRing
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.ComparisonMaps
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.DeRhamLattice
import Gln.Reciprocity.FontaineMazur.Character.Reduction

set_option maxHeartbeats 200000

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

open FontaineMazurTheory LocalGlobalCompatibility

theorem weilDeligneDefinitionsAgree_holds : WeilDeligneDefinitionsAgree := fun F _ i ℓ _ r ρ cont deRham v e along V => by
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ (ρ.comp i.autCongr.toMonoidHom) := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := deRham.coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
    exact ⟨f, mem, fun g s k => eq g _ fun x => by simpa using k (i.symm x)⟩
  exact ⟨isWeilDeligneAt_of_isFontaine (exists_toFontaine ℓ).choose_spec (cont.comp (Character.Euler.continuous_autCongr i)) dR along,
    IsFontaineWeilDeligneAt.isFontaine (exists_fromFontaine ℓ).choose_spec along⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
