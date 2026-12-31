import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.FaltingsStatement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.DeRhamPeriods
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.CohomologySummand
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.RestrictionOfScalars
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.LatticeWeights

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem DeRhamComparison.DeRhamPeriods₃.deRham_of_isCohomology {p : ℕ} [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {d : ℕ} (hf : IsVariety d f) {i r : ℕ} {ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)}
    {L : PadicHodge.LRep p r} (h : IsCohomology f i ρ) (hL : ∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) :
    PadicHodge.DeR F.fixingSubgroup L := by
  obtain ⟨B, _, _, α, e, linear, moves⟩ := exists_field (p := p) isField isUnit_p PadicHodge.σD
  obtain ⟨m, R, b, cont, hb, wt⟩ := exists_hasWeights (isVariety_restrict (K := ℚ_[p]) hf) i
  have := hf.isProper
  exact deR e linear moves (summand_of_isCohomology α F f _ rfl ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp R) b
    (cont.matrix_map continuous_subtype_val) (adm_of_hasWeights e linear moves cont wt) hb h hL) F.fixingSubgroup_isOpen

theorem faltingsDeRham : FaltingsDeRham := fun p _ F _ _ _ _ hf i =>
  ⟨(exists_isCohomology p (PadicAlgCl p) hf.sp i).elim fun r k => k.elim fun ρ h =>
    ⟨r, ρ, Function.extend (AlgEquiv.restrictScalars ℚ_[p]) ρ 1, h, fun g => (AlgEquiv.restrictScalars_injective ℚ_[p]).extend_apply _ _ g⟩,
    fun _ _ _ h hL => DeRhamComparison.DeRhamPeriods₃.deRham_of_isCohomology F hf h hL⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
