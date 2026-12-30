import Mathlib

noncomputable section

open PowerSeries

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p


def IsBounded (f : 𝕂⟦X⟧) : Prop :=
  (∃ E : IntermediateField ℚ_[p] 𝕂, FiniteDimensional ℚ_[p] E ∧ ∀ n, coeff n f ∈ E) ∧ ∃ c : ℝ, ∀ n, ‖coeff n f‖ ≤ c

theorem IsBounded.add {f g : 𝕂⟦X⟧} (hf : IsBounded f) (hg : IsBounded g) : IsBounded (f + g) := by
  obtain ⟨⟨E, hE, hfE⟩, a, ha⟩ := hf
  obtain ⟨⟨E', hE', hgE⟩, b, hb⟩ := hg
  refine ⟨⟨E ⊔ E', inferInstance, fun n => ?_⟩, a + b, fun n => ?_⟩
  · rw [map_add]
    exact add_mem ((le_sup_left : E ≤ E ⊔ E') (hfE n)) ((le_sup_right : E' ≤ E ⊔ E') (hgE n))
  · rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (ha n) (hb n))

theorem IsBounded.mul {f g : 𝕂⟦X⟧} (hf : IsBounded f) (hg : IsBounded g) : IsBounded (f * g) := by
  obtain ⟨⟨E, hE, hfE⟩, a, ha⟩ := hf
  obtain ⟨⟨E', hE', hgE⟩, b, hb⟩ := hg
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  refine ⟨⟨E ⊔ E', inferInstance, fun n => ?_⟩, a * b, fun n => ?_⟩
  · rw [coeff_mul]
    exact sum_mem fun x _ =>
      mul_mem ((le_sup_left : E ≤ E ⊔ E') (hfE _)) ((le_sup_right : E' ≤ E ⊔ E') (hgE _))
  · rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha0 hb0) fun x _ => ?_
    rw [norm_mul]
    exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ha0

theorem isBounded_coe (P : Polynomial 𝕂) : IsBounded (P : 𝕂⟦X⟧) := by
  refine ⟨⟨IntermediateField.adjoin ℚ_[p] (P.coeffs : Set 𝕂),
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    fun n => ?_⟩, ∑ i ∈ P.support, ‖P.coeff i‖, fun n => ?_⟩
  · rw [Polynomial.coeff_coe]
    by_cases h : P.coeff n = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2
        (Polynomial.mem_coeffs_iff.2 ⟨n, Polynomial.mem_support_iff.2 h, rfl⟩))
  · rw [Polynomial.coeff_coe]
    by_cases h : P.coeff n = 0
    · rw [h, norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · exact Finset.single_le_sum (f := fun i => ‖P.coeff i‖) (fun _ _ => norm_nonneg _)
        (Polynomial.mem_support_iff.2 h)

theorem isBounded_C (c : 𝕂) : IsBounded (C c) := by
  simpa using isBounded_coe (Polynomial.C c)

theorem isBounded_X_sub (c : 𝕂) : IsBounded (X - C c) := by
  have h := (isBounded_coe (Polynomial.X : Polynomial 𝕂)).add (isBounded_C (-c))
  rwa [Polynomial.coe_X, map_neg, ← sub_eq_add_neg] at h

theorem IsBounded.map {f : 𝕂⟦X⟧} (hf : IsBounded f) (g : Gal(𝕂/ℚ_[p])) : IsBounded (PowerSeries.map (g : 𝕂 →+* 𝕂) f) := by
  obtain ⟨⟨E, hE, hfE⟩, a, ha⟩ := hf
  refine ⟨⟨E.map g.toAlgHom, ?_, fun n => ?_⟩, a, fun n => ?_⟩
  · exact (IntermediateField.intermediateFieldMap g E).toLinearEquiv.finiteDimensional
  · rw [coeff_map]
    exact ⟨_, hfE n, rfl⟩
  · rw [coeff_map]
    have h := spectralNorm_eq_of_equiv g (coeff n f)
    rw [PadicAlgCl.spectralNorm_eq, PadicAlgCl.spectralNorm_eq] at h
    exact h.symm.le.trans (ha n)

variable (p) in
def Bounded : Subalgebra 𝕂 𝕂⟦X⟧ where
  carrier := {f | IsBounded f}
  add_mem' := IsBounded.add
  mul_mem' := IsBounded.mul
  algebraMap_mem' := isBounded_C

def IsPrincipalUnit (w : 𝕂⟦X⟧) : Prop := IsBounded w ∧ constantCoeff w = 1 ∧ ∀ n, ‖coeff n w‖ ≤ 1

namespace Bounded

def integers (E : IntermediateField ℚ_[p] 𝕂) : Subring 𝕂 where
  carrier := {x | x ∈ E ∧ ‖x‖ ≤ 1}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  neg_mem' ha := ⟨neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem isPrincipalUnit_map (E : IntermediateField ℚ_[p] 𝕂) [hE : FiniteDimensional ℚ_[p] E]
    (v : (integers E)⟦X⟧) (hv : constantCoeff v = 1) :
    IsPrincipalUnit (PowerSeries.map (integers E).subtype v) := by
  have h1 : ∀ n, ‖coeff n (PowerSeries.map (integers E).subtype v)‖ ≤ 1 := fun n => by
    rw [coeff_map]; exact (coeff n v).2.2
  refine ⟨⟨⟨E, hE, fun n => ?_⟩, 1, h1⟩, ?_, h1⟩
  · rw [coeff_map]; exact (coeff n v).2.1
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hv,
      map_one]

theorem exists_lift {w : 𝕂⟦X⟧} (h : IsPrincipalUnit w) :
    ∃ (E : IntermediateField ℚ_[p] 𝕂) (_ : FiniteDimensional ℚ_[p] E) (v : (integers E)⟦X⟧),
      constantCoeff v = 1 ∧ w = PowerSeries.map (integers E).subtype v := by
  obtain ⟨⟨⟨E, hE, hwE⟩, -⟩, h0, h1⟩ := h
  refine ⟨E, hE, PowerSeries.mk fun n => ⟨coeff n w, hwE n, h1 n⟩, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    apply Subtype.ext
    simpa using h0
  · ext n
    rw [coeff_map, coeff_mk]
    rfl

theorem isUnit_natCast (E : IntermediateField ℚ_[p] 𝕂) {ℓ : ℕ} (prime : ℓ.Prime) (ne : ℓ ≠ p) :
    IsUnit (ℓ : integers E) := by
  have hn : ‖(ℓ : 𝕂)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] 𝕂) ℓ, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2
      ((Nat.coprime_primes (Fact.out : p.Prime) prime).2 ne.symm)
  have h0 : (ℓ : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 prime.ne_zero
  refine isUnit_iff_exists_inv.2
    ⟨⟨(ℓ : 𝕂)⁻¹, inv_mem (natCast_mem E ℓ), by rw [norm_inv, hn, inv_one]⟩, ?_⟩
  apply Subtype.ext
  simpa using mul_inv_cancel₀ h0

theorem exists_root_of_isUnit {S : Type*} [CommRing S] (v : S⟦X⟧) (hv : constantCoeff v = 1)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hu : IsUnit (ℓ : S)) :
    ∃ v' : S⟦X⟧, constantCoeff v' = 1 ∧ v' ^ ℓ = v := by
  obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian (I := (Ideal.span {X} : Ideal S⟦X⟧))
    (Polynomial.X ^ ℓ - Polynomial.C v) (Polynomial.monic_X_pow_sub_C v hℓ.ne') 1
    (by rw [Ideal.mem_span_singleton, X_dvd_iff]; simp [hv])
    (by
      have h2 := (hu.map (C (R := S))).map (Ideal.Quotient.mk (Ideal.span {X} : Ideal S⟦X⟧))
      simpa [Polynomial.derivative_X_pow] using h2)
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, map_one, sub_eq_zero] at ha1
  refine ⟨a, ha1, ?_⟩
  simpa [sub_eq_zero] using ha

end Bounded

theorem IsPrincipalUnit.exists_inv {w : 𝕂⟦X⟧} (h : IsPrincipalUnit w) : ∃ w', IsPrincipalUnit w' ∧ w * w' = 1 := by
  obtain ⟨E, hE, v, hv, rfl⟩ := Bounded.exists_lift h
  refine ⟨_, Bounded.isPrincipalUnit_map E (invOfUnit v 1) (by simp), ?_⟩
  rw [← map_mul, mul_invOfUnit v 1 (by simpa using hv), map_one]

theorem IsPrincipalUnit.exists_root {w : 𝕂⟦X⟧} (h : IsPrincipalUnit w) {ℓ : ℕ} (prime : ℓ.Prime) (ne : ℓ ≠ p) :
    ∃ w', IsPrincipalUnit w' ∧ w' ^ ℓ = w := by
  obtain ⟨E, hE, v, hv, rfl⟩ := Bounded.exists_lift h
  obtain ⟨v', hv', hpow⟩ :=
    Bounded.exists_root_of_isUnit v hv prime.pos (Bounded.isUnit_natCast E prime ne)
  exact ⟨_, Bounded.isPrincipalUnit_map E v' hv', by rw [← map_pow, hpow]⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
