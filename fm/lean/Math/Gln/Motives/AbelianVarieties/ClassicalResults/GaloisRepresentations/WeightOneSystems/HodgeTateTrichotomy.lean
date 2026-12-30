import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.GaloisStatements
import Gln.Results.Clauses.LFunctions.SerreFactors.Main
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.TateTwists
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Semisimple
import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.ArtinType
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.SatakeFromPointCounts
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.HodgeTateWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

open MainClauses.ArithmeticGeometry ReciprocityAllWeights.LocalGlobalCompatibility Collection.Top
open CharactersWithLocalConditions (Fld Qb)

variable {k : Fld} [NumberField k] {ℓ n : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (c : Qb ≃ₐ[k] AlgebraicClosure k)
  {r : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ)}

theorem three_exact (pos : 0 < n) (g : ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric r) : ∃ P w, ReciprocityAllWeights.GaloisAwayFromEll.Matches σ r P ∧
    (IsExact σ (r.comp c.autCongr.toMonoidHom) {AutomorphicTensorProduct.cf P pos} fun _ => w) ∧ (∃ e h a, HasWeights (r.comp c.autCongr.toMonoidHom) e h ∧ a ∈ h) ∧
    ∀ e h, HasWeights (r.comp c.autCongr.toMonoidHom) e h → ∀ a ∈ h, ∃ e' h', HasWeights (r.comp c.autCongr.toMonoidHom) e' h' ∧ w - a ∈ h' := by
  obtain ⟨P, -, m⟩ := (reciprocity.1.2 k c ℓ σ n pos).automorphic r g
  obtain ⟨w, -, y⟩ := Factor.exists_isExact reciprocity.1 reciprocity.2.2.2.2.1 reciprocity.2.2.2.2.2 c pos g m
  obtain ⟨D, S, -⟩ := (serreFactorsOfExact k ℓ σ n _ _ w y).1
  let ι : Qb →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := PadicAlgCl ℓ)).toRingHom
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (pos.trans_eq (Hodge.card_weights (S.weights ι)).symm)
  refine ⟨P, w, m, y, ⟨ι, _, a, S.weights ι, ha⟩, fun e h wt a ha => ?_⟩
  obtain rfl := wt.unique (S.weights e)
  obtain ⟨e', eq⟩ := (Factor.embeddings k).1 ℓ σ (ComplexEmbedding.conjugate (σ.toRingHom.comp (e.comp (algebraMap k Qb))))
  refine ⟨e', _, S.weights e', ?_⟩
  rw [eq, S.symm]
  exact Multiset.mem_map_of_mem _ ha

include σ in
theorem three_finite (pos : 0 < n) (g : ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric r)
    (all : ∀ e h, HasWeights (r.comp c.autCongr.toMonoidHom) e h → ∀ a ∈ h, a = 0) : (Set.range r).Finite := by
  obtain ⟨P, w, m, y, ⟨e, h, a, wt, ha⟩, symm⟩ := three_exact σ c pos g
  obtain rfl : w = 0 := by
    obtain ⟨e', h', wt', ha'⟩ := symm e h wt a ha
    have := all e h wt a ha
    have := all e' h' wt' _ ha'
    omega
  refine Deligne.s_finite k ℓ σ n r P pos g m ?_ fun τ => ?_
  · have : (P.twAbs (((0 : ℤ) : ℂ) / 2)).Unitary := Factor.unit y _ (Multiset.mem_map_of_mem _ (Multiset.mem_singleton_self _))
    rwa [Int.cast_zero, zero_div, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero] at this
  · obtain ⟨ι, rfl⟩ := (Factor.embeddings k).1 ℓ σ τ
    have wt := Factor.hasWeights y ι
    have := Hodge.inf_eq y wt
    rw [Multiset.singleton_bind, Multiset.eq_replicate.2 ⟨Hodge.card_weights wt, all _ _ wt⟩] at this
    simpa using this

theorem l_three : LThree := fun k _ ℓ _ σ c n r geo irr all => by
  have g : ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric r := ⟨geo.1, irr.2, geo.2, geo.3⟩
  have geo' : IsGeometric ((r.comp c.autCongr.toMonoidHom).comp c.autCongr.symm.toMonoidHom) := by
    rwa [show (r.comp c.autCongr.toMonoidHom).comp c.autCongr.symm.toMonoidHom = r from MonoidHom.ext fun x => congrArg r (c.autCongr.apply_symm_apply x)]
  obtain ⟨P, w, -, y, ⟨e, h, a, wt, ha⟩, symm⟩ := three_exact σ c irr.1 g
  have both (e h) (wt : HasWeights (r.comp c.autCongr.toMonoidHom) e h) (a) (ha : a ∈ h) : (a = 0 ∨ a = 1) ∧ (w - a = 0 ∨ w - a = 1) := by
    obtain ⟨e', h', wt', ha'⟩ := symm e h wt a ha
    exact ⟨all e h wt a ha, all e' h' wt' _ ha'⟩
  obtain rfl | rfl | rfl : w = 0 ∨ w = 2 ∨ w = 1 := by
    have := both e h wt a ha
    omega
  · exact .inl (three_finite σ c irr.1 g fun e h wt a ha => by have := both e h wt a ha; omega)
  · obtain ⟨⟨R₀, tw⟩, keeps⟩ := PureGeometricRepresentations.st_twist k c ℓ n (r.comp c.autCongr.toMonoidHom) (-1)
    obtain ⟨r₀, geo₀, rfl⟩ : ∃ r₀ : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ), IsGeometric r₀ ∧ R₀ = r₀.comp c.autCongr.toMonoidHom :=
      ⟨_, (keeps R₀ tw).1 geo', (DualFunctionalEquation.comp_symm_comp c R₀).symm⟩
    have g₀ : ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric r₀ := ⟨geo₀.1, fun U hU => g.2 U fun x v mem => by
      obtain ⟨x, rfl⟩ := c.autCongr.surjective x
      rw [show (r (c.autCongr x)).val = _ from tw.symm x, Matrix.smul_mulVec]
      exact U.smul_mem _ (hU _ v mem), geo₀.2, geo₀.3⟩
    have fin := three_finite σ c irr.1 g₀ fun e h wt a ha => by
      have := both e _ (tw.symm.hasWeights wt) _ (Multiset.mem_map_of_mem _ ha)
      omega
    refine .inr (.inl ((fin.image Units.val).subset ?_))
    rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := c.autCongr.surjective x
    refine ⟨_, ⟨c.autCongr x, rfl⟩, (tw x).trans ?_⟩
    have eq : cyclotomicCharacter Qb ℓ (x.restrictScalars ℚ).toRingEquiv = cyclotomicCharacter (AlgebraicClosure k) ℓ (c.autCongr x).toRingEquiv :=
      Twist.cyclotomic_congr ℓ c.toRingEquiv.toRingHom fun z => congrArg (fun t => c (x t)) (c.symm_apply_apply z).symm
    rw [zpow_neg_one, inv_inv, kappa, eq]
    rfl
  · exact .inr (.inr (DualFunctionalEquation.isPure_of_exact c LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal geo' y fun _ _ => rfl))

end AbelianMotives.ClassicalResults₂.WeightOneSystems
