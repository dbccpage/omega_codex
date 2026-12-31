import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.LocalStatements

set_option autoImplicit false

noncomputable section

open Polynomial Matrix

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

theorem IsFactor.map_eq {E : Type} [CommRing E] {τ : E →+* ℂ} {q : ℕ} {R : E[X]} {Z : Multiset ℂ} (h : IsFactor τ q R Z) (one : 1 < q) :
    R.map τ = (Z.map fun α => 1 - C α * X).prod := by
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((q ^ n : ℕ) : ℂ))
    (Nat.cast_injective.comp (Nat.pow_right_injective one)) fun n => ?_)
  have := h (-n)
  rw [neg_neg, Complex.cpow_natCast, ← Nat.cast_pow] at this
  refine ((eval_map τ _).trans this).trans ?_
  generalize ((q ^ n : ℕ) : ℂ) = t
  simp [eval_multiset_prod]

theorem map_det_one_sub {L W : Type} [Field L] [AddCommGroup W] [Module L W] [Module.Finite L W] (σ : L →+* ℂ) (f : Module.End L W) (T : L) :
    σ (LinearMap.det (1 - T • f)) = ((f.charpoly.map σ).roots.map fun α => 1 - α * σ T).prod := by
  obtain rfl | ne := eq_or_ne T 0
  · simp
  have eq : 1 - T • f = T • (algebraMap L (Module.End L W) T⁻¹ - f) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_inv_smul₀ ne]
  rw [eq, LinearMap.det_smul, ← LinearMap.eval_charpoly, map_mul, map_pow, ← eval₂_hom, ← eval_map,
    (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (f.charpoly_monic.map σ), ← f.charpoly_natDegree, ← natDegree_map σ,
    ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  exact congrArg _ (Multiset.map_congr rfl fun α _ => by rw [mul_sub, ← map_mul, mul_inv_cancel₀ ne, map_one, mul_comm])

theorem reflect_prod (Z : Multiset ℂ) : (Z.map fun α => 1 - C α * X).prod.natDegree ≤ Z.card ∧
    (Z.map fun α => 1 - C α * X).prod.reflect Z.card = (Z.map (X - C ·)).prod := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons α Z ih =>
    have d : (1 - C α * X).natDegree ≤ 1 := by compute_degree
    have r : (1 - C α * X).reflect 1 = X - C α := by
      rw [reflect_sub, reflect_C_mul, reflect_one, reflect_one_X, pow_one, mul_one]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm, reflect_mul _ _ d ih.1, r, ih.2]
    exact ⟨natDegree_mul_le.trans (add_le_add d ih.1), rfl⟩

theorem l_poly : EulerPolynomialProperties where
  det E L _ _ σ j τ q n M U Q R one eq h f := by
    obtain ⟨keeps, rfl⟩ := h
    refine ⟨keeps, fun T => σ.toRingHom.injective ?_⟩
    rw [map_det_one_sub, ← eval₂_hom, ← eval_map, Polynomial.map_map, show σ.toRingHom.comp j = τ from RingHom.ext eq, f.map_eq one]
    simp [eval_multiset_prod]
  integral E _ τ q R Z one f int i := by
    refine (isIntegral_algHom_iff τ.toIntAlgHom τ.injective).1 (show IsIntegral ℤ (τ _) from ?_)
    rw [← coeff_map, f.map_eq one]
    refine Multiset.prod_induction (fun p : ℂ[X] => ∀ n, IsIntegral ℤ (p.coeff n)) _ (fun a b ha hb n => ?_) (fun n => ?_) (fun a mem n => ?_) i
    · rw [coeff_mul]
      exact IsIntegral.sum _ fun c _ => (ha _).mul (hb _)
    · simp [coeff_one, apply_ite, isIntegral_one, isIntegral_zero]
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 mem
      rw [coeff_sub, coeff_C_mul]
      exact .sub (by simp [coeff_one, apply_ite, isIntegral_one, isIntegral_zero])
        ((int α hα).mul (by simp [coeff_X, apply_ite, isIntegral_one, isIntegral_zero]))
  integer R int := by
    obtain ⟨Q, rfl⟩ := (mem_lifts (f := algebraMap ℤ ℚ) R).1 ((lifts_iff_coeff_lifts _).2 fun n => IsIntegrallyClosed.algebraMap_eq_of_integral (int n))
    exact ⟨Q, fun z => ⟨(aeval_map_algebraMap ℚ z Q).symm, rfl⟩⟩
  reflect E _ τ q R Z one f int := ⟨R.reflect Z.card, fun i => by rw [coeff_reflect]; exact int _, by
    rw [← reflect_map, f.map_eq one, (reflect_prod Z).2]⟩
  weights h n l _ card mem eq := by
    have split : h = Multiset.replicate (h.count 0) 0 + Multiset.replicate (h.count 1) 1 := Multiset.ext.2 fun a => by
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases m : a ∈ h
      · obtain rfl | rfl := mem a m <;> simp
      · have z := Multiset.count_eq_zero.2 m
        split_ifs <;> subst_vars <;> omega
    have same : l.count (-1 / 2) = h.count 1 := by
      rw [eq, ← Multiset.count_map_eq_count' (fun a : ℤ => 1 / 2 - (a : ℂ)) h (sub_right_injective.comp Int.cast_injective) 1]
      norm_num
    have sum := congrArg Multiset.card split
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at sum
    rwa [same, show n - h.count 1 = h.count 0 by omega]

end AbelianMotives.ClassicalResults₂.WeightOneSystems
