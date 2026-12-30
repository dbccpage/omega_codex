import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.DeRhamStatement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.BaseFieldExtension
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.DecompositionGroups

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Number

theorem of_agrees (agree : ReciprocityAllWeights.LocalGlobalCompatibility.DeRhamDefinitionsAgree) (h : DeRhamOverPAdicFields) : DeRhamOverNumberFields := by
  intro k _ X f d hf ℓ _ i
  refine ⟨exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i, fun r ρ hρ ι => ?_⟩
  have cont : Continuous (ρ.comp ι.autCongr.symm.toMonoidHom) := (hρ.continuous hf.sp).comp (continuous_autCongr ι)
  refine (agree k ℓ r _ cont).2.2 fun e H L loc => ?_
  obtain ⟨group, value⟩ := loc
  obtain ⟨F, a, fin, ha, fixes⟩ := exists_field ℚ_[ℓ] (e.comp (algebraMap k (AlgebraicClosure k)))
  obtain rfl : F.fixingSubgroup = H := Subgroup.ext fun g => (fixes g).trans (group g).symm
  obtain ⟨Y, f', ρ', var, coh, same⟩ := exists_baseChange (F := F) (Ω' := PadicAlgCl ℓ) hf hρ a
    (e.comp ι.toRingEquiv.toRingHom) fun x => (congrArg e (ι.commutes x)).trans (ha x).symm
  refine (h ℓ F Y f' d var i).2 r ρ' L coh fun g => ?_
  obtain ⟨s, hs⟩ := exists_restriction (k := k) e g.toRingEquiv fun x =>
    (congrArg g (ha x).symm).trans ((g.commutes (a x)).trans (ha x))
  exact (value (g.restrictScalars ℚ_[ℓ]) s hs).trans
    (same (ι.autCongr.symm s) g fun x => (congrArg e (autCongr_symm_apply ι s x)).trans (hs (ι x)))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Number
