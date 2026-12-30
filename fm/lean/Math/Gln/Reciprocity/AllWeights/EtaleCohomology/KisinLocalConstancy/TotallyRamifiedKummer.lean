import Mathlib

noncomputable section

open IntermediateField WithZero

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Ramified

theorem exists_sum {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] {ℓ : ℕ} (pos : ℓ ≠ 0) {α : Ω} {u : M}
    (root : α ^ ℓ = algebraMap M Ω u) {x : Ω} (hx : x ∈ M⟮α⟯) :
    ∃ c : ℕ → M, x = ∑ j ∈ Finset.range ℓ, algebraMap M Ω (c j) * α ^ j := by
  have hm : (Polynomial.X ^ ℓ - Polynomial.C u).Monic := Polynomial.monic_X_pow_sub_C u pos
  have hd : (Polynomial.X ^ ℓ - Polynomial.C u).natDegree = ℓ := Polynomial.natDegree_X_pow_sub_C
  have hr : Polynomial.aeval α (Polynomial.X ^ ℓ - Polynomial.C u) = 0 := by simp [root]
  have halg : IsAlgebraic M α := ⟨_, hm.ne_zero, hr⟩
  have hx' : x ∈ M⟮α⟯.toSubalgebra := hx
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic halg, Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, hp⟩ := hx'
  have h1 : (Polynomial.X ^ ℓ - Polynomial.C u) ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hd
    exact pos hd.symm
  have hlt := Polynomial.natDegree_modByMonic_lt p hm h1
  rw [hd] at hlt
  refine ⟨fun j => (Polynomial.modByMonic p (Polynomial.X ^ ℓ - Polynomial.C u)).coeff j, ?_⟩
  have h2 := Polynomial.aeval_eq_sum_range' hlt α
  rw [Polynomial.aeval_modByMonic_eq_self_of_root hr] at h2
  simp only [Algebra.smul_def] at h2
  rw [← h2, ← hp]
  rfl

theorem index_eq {M : Type} [Field M] (v : Valuation M ℤᵐ⁰) {ℓ : ℕ} (prime : ℓ.Prime) {u : M}
    (ramified : ¬(ℓ : ℤ) ∣ log (v u)) {a b : M} {i j : ℕ} (hi : i < ℓ) (hj : j < ℓ)
    (hne : v (b ^ ℓ * u ^ j) ≠ 0) (heq : v (a ^ ℓ * u ^ i) = v (b ^ ℓ * u ^ j)) : i = j := by
  have hne' := hne
  rw [← heq] at hne'
  simp only [map_mul, map_pow] at hne hne' heq
  have h := congrArg log heq
  rw [log_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne'),
    log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at h
  simp only [log_pow, nsmul_eq_mul] at h
  have hdvd : (ℓ : ℤ) ∣ ((i : ℤ) - j) * log (v u) :=
    ⟨log (v b) - log (v a), by linear_combination h⟩
  rcases (Nat.prime_iff_prime_int.mp prime).dvd_or_dvd hdvd with h2 | h2
  · have h3 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2 (by omega)
    omega
  · exact absurd h2 ramified

theorem sum_mem_iff {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] (v : Valuation M ℤᵐ⁰) {ℓ : ℕ}
    (prime : ℓ.Prime) {α : Ω} {u : M} (root : α ^ ℓ = algebraMap M Ω u)
    (ramified : ¬(ℓ : ℤ) ∣ log (v u)) {O : ValuationSubring Ω}
    (h : O.comap (algebraMap M Ω) = v.valuationSubring) (c : ℕ → M) :
    (∑ j ∈ Finset.range ℓ, algebraMap M Ω (c j) * α ^ j) ∈ O ↔
      ∀ j ∈ Finset.range ℓ, v (c j ^ ℓ * u ^ j) ≤ 1 := by
  classical
  have hE : (O.valuation.comap (algebraMap M Ω)).IsEquiv v := by
    refine Valuation.isEquiv_iff_val_le_one.mpr fun {x} => ?_
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
      ← Valuation.mem_valuationSubring_iff, ← h, ValuationSubring.mem_comap]
  have hpow : ∀ j, O.valuation (algebraMap M Ω (c j) * α ^ j) ^ ℓ =
      (O.valuation.comap (algebraMap M Ω)) (c j ^ ℓ * u ^ j) := by
    intro j
    rw [Valuation.comap_apply, ← map_pow, mul_pow, ← pow_mul, mul_comm j ℓ, pow_mul, root]
    simp only [map_mul, map_pow]
  have hle : ∀ j, O.valuation (algebraMap M Ω (c j) * α ^ j) ≤ 1 ↔ v (c j ^ ℓ * u ^ j) ≤ 1 := by
    intro j
    rw [← hE.le_one_iff_le_one, ← hpow, pow_le_one_iff_of_nonneg zero_le prime.ne_zero]
  rw [← ValuationSubring.valuation_le_one_iff]
  simp only [← hle]
  refine ⟨fun hs => ?_, fun hs => O.valuation.map_sum_le hs⟩
  obtain ⟨j, hj, hmax⟩ := (Finset.range ℓ).exists_max_image
    (fun j => O.valuation (algebraMap M Ω (c j) * α ^ j)) ⟨0, Finset.mem_range.mpr prime.pos⟩
  suffices hj1 : O.valuation (algebraMap M Ω (c j) * α ^ j) ≤ 1 from
    fun i hi => (hmax i hi).trans hj1
  by_cases h0 : O.valuation (algebraMap M Ω (c j) * α ^ j) = 0
  · rw [h0]; exact zero_le_one
  rw [← O.valuation.map_sum_eq_of_lt (f := fun j => algebraMap M Ω (c j) * α ^ j) hj]
  · exact hs
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  refine lt_of_le_of_ne (hmax i hi.1) fun he => hi.2 ?_
  refine index_eq v prime ramified (a := c i) (b := c j) (Finset.mem_range.mp hi.1)
    (Finset.mem_range.mp hj) ?_ ?_
  · rw [Ne, ← hE.eq_zero, ← hpow]
    exact pow_ne_zero _ h0
  · rw [← hE.eq_iff, ← hpow, ← hpow, he]

end Ramified

theorem comap_adjoin_eq {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] (v : Valuation M ℤᵐ⁰) {ℓ : ℕ} (prime : ℓ.Prime) {α : Ω} {u : M}
    (root : α ^ ℓ = algebraMap M Ω u) (ramified : ¬(ℓ : ℤ) ∣ log (v u)) {O O' : ValuationSubring Ω}
    (h : O.comap (algebraMap M Ω) = v.valuationSubring) (h' : O'.comap (algebraMap M Ω) = v.valuationSubring) :
    O.comap (algebraMap M⟮α⟯ Ω) = O'.comap (algebraMap M⟮α⟯ Ω) := by
  ext x
  obtain ⟨c, hc⟩ := Ramified.exists_sum prime.ne_zero root x.2
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  change (x : Ω) ∈ O ↔ (x : Ω) ∈ O'
  rw [hc, Ramified.sum_mem_iff v prime root ramified h, Ramified.sum_mem_iff v prime root ramified h']

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
