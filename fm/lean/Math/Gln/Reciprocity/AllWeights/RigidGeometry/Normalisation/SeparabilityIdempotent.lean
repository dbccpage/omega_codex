import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.IntegralClosureProduct

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {R₀ A : Type} [CommRing R₀] [CommRing A] {R : Type} [CommRing R] [Algebra R₀ R]

namespace HullSplit

open TensorProduct

theorem exists_numerator (q : ℕ) (S : Type) [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]
    [IsLocalization.Away (q : R) S] (t : S ⊗[R₀] S) : ∃ (k : ℕ) (t' : R ⊗[R₀] R),
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R S) (IsScalarTower.toAlgHom R₀ R S) t' = (q : S ⊗[R₀] S) ^ k * t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul s s' =>
    obtain ⟨k, r, hr⟩ := IsLocalization.Away.surj (q : R) s
    obtain ⟨k', r', hr'⟩ := IsLocalization.Away.surj (q : R) s'
    refine ⟨k + k', r ⊗ₜ r', ?_⟩
    have h1 : (q : S ⊗[R₀] S) ^ k = ((q : S) ^ k) ⊗ₜ 1 := by
      rw [← Algebra.TensorProduct.includeLeft_apply (S := R₀), map_pow, map_natCast]
    have h2 : (q : S ⊗[R₀] S) ^ k' = 1 ⊗ₜ ((q : S) ^ k') := by
      rw [← Algebra.TensorProduct.includeRight_apply, map_pow, map_natCast]
    rw [map_natCast] at hr hr'
    rw [pow_add, h1, h2, Algebra.TensorProduct.map_tmul, IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply, ← hr, ← hr']
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm]
  | add x y hx hy =>
    obtain ⟨k, t, ht⟩ := hx
    obtain ⟨k', t', ht'⟩ := hy
    refine ⟨k + k', (q : R ⊗[R₀] R) ^ k' * t + (q : R ⊗[R₀] R) ^ k * t', ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast, ht, ht']
    ring

theorem separability (q : ℕ) [Algebra.Etale R₀ (Localization.Away (q : R))] :
    ∃ (k : ℕ) (F : Finset (R × R)), ∀ (C : Type) [CommRing C], (∀ x : C, (q : C) * x = 0 → x = 0) → ∀ a b : R →+* C,
      (∀ x, a (algebraMap R₀ R x) = b (algebraMap R₀ R x)) →
      (∀ s, (b s - a s) * ∑ j ∈ F, a j.1 * b j.2 = 0) ∧ ∑ j ∈ F, b j.1 * b j.2 = (q : C) ^ k := by
  obtain ⟨t, h1, h2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R₀) (S := Localization.Away (q : R))).1 inferInstance
  obtain ⟨k, t', ht⟩ := exists_numerator (R := R) q (Localization.Away (q : R)) t
  obtain ⟨F, rfl⟩ := TensorProduct.exists_finset t'
  refine ⟨k, F, fun C _ tf a b hab => ?_⟩
  have inj := injective_away (Localization.Away (q : C)) tf
  have hu : IsUnit (q : Localization.Away (q : C)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (q : C)) (q : C)
  generalize algebraMap C (Localization.Away (q : C)) = ι at inj
  letI : Algebra R₀ (Localization.Away (q : C)) := (ι.comp (b.comp (algebraMap R₀ R))).toAlgebra
  have ext : ∀ a : R →+* C, (∀ x, a (algebraMap R₀ R x) = b (algebraMap R₀ R x)) →
      ∃ a' : Localization.Away (q : R) →ₐ[R₀] Localization.Away (q : C), ∀ r, a' (algebraMap R _ r) = ι (a r) := by
    intro a ha
    have hq : IsUnit ((ι.comp a) (q : R)) := by rw [map_natCast]; exact hu
    refine ⟨⟨IsLocalization.Away.lift (q : R) hq, fun x => ?_⟩, fun r => IsLocalization.Away.lift_eq (q : R) hq r⟩
    rw [IsScalarTower.algebraMap_apply R₀ R]
    exact (IsLocalization.Away.lift_eq (q : R) hq _).trans (congrArg ι (ha x))
  obtain ⟨a', ha'⟩ := ext a hab
  obtain ⟨b', hb'⟩ := ext b fun _ => rfl
  simp only [map_sum, Algebra.TensorProduct.map_tmul, IsScalarTower.toAlgHom_apply] at ht
  refine ⟨fun s => inj ?_, inj ?_⟩
  · have e1 := congrArg (Algebra.TensorProduct.productMap a' b') ht
    have e2 := congrArg (Algebra.TensorProduct.productMap a' b') (h1 (algebraMap R _ s))
    simp only [map_sum, map_mul, map_sub, map_pow, map_natCast, map_zero, map_one, Algebra.TensorProduct.productMap_apply_tmul,
      ha', hb', one_mul, mul_one] at e1 e2 ⊢
    rw [e1, mul_left_comm, e2, mul_zero]
  · have e1 := congrArg (fun z => b' (Algebra.TensorProduct.lmul' R₀ z)) ht
    simp only [map_sum, map_mul, map_pow, map_natCast, h2, map_one, mul_one, Algebra.TensorProduct.lmul'_apply_tmul, hb'] at e1 ⊢
    exact e1

theorem unit_mem {q k : ℕ} {F : Finset (R × R)}
    (sep : ∀ (C : Type) [CommRing C], (∀ x : C, (q : C) * x = 0 → x = 0) → ∀ a b : R →+* C,
      (∀ x, a (algebraMap R₀ R x) = b (algebraMap R₀ R x)) →
      (∀ s, (b s - a s) * ∑ j ∈ F, a j.1 * b j.2 = 0) ∧ ∑ j ∈ F, b j.1 * b j.2 = (q : C) ^ k)
    {H : Type} [CommRing H] [Algebra A H] (tf : ∀ x : H, (q : H) * x = 0 → x = 0) (y : R₀ →+* A) (r : R →+* H)
    (hr : ∀ x, r (algebraMap R₀ R x) = algebraMap A H (y x)) {e : A} (he : IsIdempotentElem e)
    (π : H →ₐ[A] A ⧸ Ideal.span {1 - e}) (ε : H) (h1 : π ε = 1)
    (h2 : ∀ x c, π x = Ideal.Quotient.mk _ c → ε * x = ε * algebraMap A H c)
    {m : ℕ} (hm : (q : A) ^ m • ε ∈ Submodule.span A (Set.range r)) : (q : A) ^ k • ε ∈ Submodule.span A (Set.range r) := by
  have hf : IsIdempotentElem (algebraMap A H e) := he.map _
  let β := Ideal.Quotient.mkₐ A (Ideal.span {1 - algebraMap A H e})
  have hβ : ∀ x, β x = 0 ↔ algebraMap A H e * x = 0 := mk_eq_zero hf
  let α := (piece H e).comp π
  have tfC : ∀ x : H ⧸ Ideal.span {1 - algebraMap A H e}, (q : H ⧸ Ideal.span {1 - algebraMap A H e}) * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective A _ x
    rw [← map_natCast β, ← map_mul, hβ] at hx
    exact (hβ x).2 (tf _ (by linear_combination hx))
  obtain ⟨s1, s2⟩ := sep _ tfC ((α : H →+* _).comp r) ((β : H →+* _).comp r) fun x => by
    simp only [RingHom.comp_apply, hr, RingHom.coe_coe, AlgHom.commutes]
  simp only [RingHom.comp_apply, RingHom.coe_coe] at s1 s2
  choose c hc using fun x : R => Ideal.Quotient.mk_surjective (π (r x))
  have hα : ∀ x, α (r x) = β (algebraMap A H (c x)) := fun x => by
    rw [AlgHom.comp_apply, ← hc, piece_mk]; rfl
  have s3 : ∀ x ∈ Submodule.span A (Set.range r), (β x - α x) * ∑ j ∈ F, α (r j.1) * β (r j.2) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact s1 s
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add]; linear_combination hx + hy
    | smul a x _ hx => rw [map_smul, map_smul, ← smul_sub, smul_mul_assoc, hx, smul_zero]
  have s4 := s3 _ hm
  have hε : α ε = 1 := by rw [AlgHom.comp_apply, h1, map_one]
  rw [map_smul, map_smul, ← smul_sub, smul_mul_assoc, Algebra.smul_def, map_pow, map_natCast, hε] at s4
  have s5 := eq_zero_of_pow_mul_eq_zero_of_regular₂ tfC _ _ s4
  have s6 : β ε * ∑ j ∈ F, α (r j.1) * β (r j.2) = β ε * ∑ j ∈ F, β (r j.1) * β (r j.2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hα, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul β ε, h2 _ _ (hc j.1).symm]
  have s7 : β (∑ j ∈ F, algebraMap A H (c j.1) * r j.2 - (q : H) ^ k * ε) = 0 := by
    simp only [map_sub, map_sum, map_mul, map_pow, map_natCast, ← hα]
    rw [s2] at s6
    linear_combination s6 - s5
  have s8 : ε * 1 = ε * algebraMap A H e := h2 1 e (by
    rw [map_one, ← map_one (Ideal.Quotient.mk (Ideal.span {1 - e})), Ideal.Quotient.eq]
    exact Ideal.subset_span rfl)
  have s9 : (q : A) ^ k • ε = e • ∑ j ∈ F, c j.1 • r j.2 := by
    simp only [Algebra.smul_def, map_pow, map_natCast]
    linear_combination (q : H) ^ k * s8 - (hβ _).1 s7
  rw [s9]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end HullSplit

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
