import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.Correspondence
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.LocalRestriction
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.DeligneConjecture

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem overPAdicFields (del : DelignePurity) : OverPAdicFields := by
  intro p ℓ _ _ ne F _ X f d hf i
  refine ⟨exists_isCohomology ℓ (PadicAlgCl p) hf.sp i, fun r ρ hρ => ?_⟩
  obtain ⟨ε⟩ := Constancy.nonempty_embedding p
  obtain ⟨k, nf, X₀, f₀, mem, h₀, hc⟩ := Constancy.exists_corresponds ne hf i ε
  obtain ⟨ρ₀, coh, same⟩ := hc.exists_isCohomology hρ
  have gal := Constancy.isGalois
  exact HasWeight.isLocallyPure (k := k) (Q := CharactersWithLocalConditions.Qb) (F := F) (ε := ε) ne (fun x : k => mem x x.2)
    (del k X₀ f₀ d h₀ ℓ i r ρ₀ coh) (coh.continuous h₀.sp) same

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
