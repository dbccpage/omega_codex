import Mathlib

set_option maxHeartbeats 200000

noncomputable section

open Filter Topology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Number

theorem exists_field (K : Type) {k Ω : Type} [Field k] [NumberField k] [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (a : k →+* Ω) : ∃ (F : IntermediateField K Ω) (a₀ : k →+* F), FiniteDimensional K F ∧ (∀ x, (a₀ x : Ω) = a x) ∧
      ∀ g : Gal(Ω/K), g ∈ F.fixingSubgroup ↔ ∀ x, g (a x) = a x := by
  let b := Module.finBasis ℚ k
  have mem (x : k) : a x ∈ IntermediateField.adjoin K (Set.range fun i => a (b i)) := by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  refine ⟨IntermediateField.adjoin K (Set.range fun i => a (b i)), a.codRestrict _ mem,
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun _ => rfl, fun g => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x => h _ (mem x), fun h x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _
  | algebraMap q => exact g.commutes q
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

variable {k Q Q' : Type} [Field k] [Field Q] [Field Q'] [Algebra k Q] [Algebra k Q']

theorem exists_restriction [Normal k Q] {Ω : Type} [Field Ω] (e : Q →+* Ω) (g : Ω ≃+* Ω)
    (fix : ∀ x : k, g (e (algebraMap k Q x)) = e (algebraMap k Q x)) : ∃ s : Gal(Q/k), ∀ x, e (s x) = g (e x) := by
  letI : Algebra Q Ω := e.toAlgebra
  letI : Algebra k Ω := (e.comp (algebraMap k Q)).toAlgebra
  haveI : IsScalarTower k Q Ω := .of_algebraMap_eq fun _ => rfl
  exact ⟨(AlgEquiv.ofRingEquiv (R := k) (f := g) fix).restrictNormal Q, fun x => AlgEquiv.restrictNormal_commutes _ Q x⟩

theorem autCongr_symm_apply (ι : Q ≃ₐ[k] Q') (s : Gal(Q'/k)) (x : Q) : ι (ι.autCongr.symm s x) = s (ι x) :=
  ι.apply_symm_apply _

theorem continuous_autCongr [Algebra.IsAlgebraic k Q'] (ι : Q ≃ₐ[k] Q') : Continuous ι.autCongr.symm.toMonoidHom := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, finite, le⟩ := (krullTopology_mem_nhds_one_iff ..).1 hU
  let b := Module.finBasis k E
  have near : ∀ᶠ g in 𝓝 (1 : Gal(Q'/k)), ∀ i, g (ι (b i)) = ι (b i) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := k) (ι (b i))).mem_nhds (one_mem _)
  rw [Filter.mem_map]
  filter_upwards [near] with g hg
  refine le ((IntermediateField.mem_fixingSubgroup_iff E (ι.autCongr.symm g)).2 fun x hx => ?_)
  have eq : (ι.autCongr.symm g).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => ι.injective ((autCongr_symm_apply ι g _).trans (hg i))
  exact LinearMap.congr_fun eq ⟨x, hx⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Number
