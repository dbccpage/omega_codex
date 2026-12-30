import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.InertiaLifting
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GoodReductionLemmas

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open NumberField MainClauses.AbelianCuspForms

theorem etale : LEtale := by
  intro K _ _ v L _ _ _ _ h
  have : IsDiscreteValuationRing (ringAt v) := Valuation.valuationSubring_isDiscreteValuationRing _
  have := GoodReductionLemmas.finite_residue v
  refine Etale.etale_of_inertia (K := K) fun Q τ hQ hu hτ => ?_
  obtain ⟨P, σ, hP, hPu, hσ, hστ⟩ := Etale.exists_lift (Ω := AlgebraicClosure K) Q τ hτ
  let j : 𝓞 (AlgebraicClosure K) →+* integralClosure (ringAt v) (AlgebraicClosure K) :=
    (algebraMap (𝓞 (AlgebraicClosure K)) (AlgebraicClosure K)).codRestrict _ fun x => x.isIntegral_coe.tower_top
  have hf := h σ ⟨P.comap j, inferInstance, ⟨Ideal.ext fun x => ?_⟩, fun x => hσ (j x)⟩
  · exact AlgEquiv.ext fun y => Subtype.ext ((hστ y).symm.trans (hf y))
  · rw [← GoodReductionLemmas.toResidue_eq_zero, GoodReductionLemmas.toResidue, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ← hu, ← hPu]
    exact Iff.rfl

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
