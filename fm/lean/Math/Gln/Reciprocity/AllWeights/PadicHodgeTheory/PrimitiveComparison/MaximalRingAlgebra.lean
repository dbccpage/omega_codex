import Mathlib

set_option maxHeartbeats 200000

open Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.MaxRing

theorem mem_map_C {W : Type} [CommRing W] (I : Ideal W) (P : W[X]) (h : (1 - X) * P ∈ I.map C) : P ∈ I.map C := by
  rw [← Ideal.mk_ker (I := I), ← Polynomial.ker_mapRingHom, RingHom.mem_ker] at h ⊢
  rw [map_mul, map_sub, map_one, coe_mapRingHom, map_X] at h
  refine (monic_X_sub_C (1 : W ⧸ I)).mul_right_eq_zero_iff.1 ?_
  rw [C_1, ← neg_sub, neg_mul, coe_mapRingHom, h, neg_zero]

theorem pow_dvd_of_dvd {M : Type} [CommRing M] {a x : M} (tf : ∀ y, a * y = 0 → y = 0) (h1 : ∀ y, a ∣ x * y → a ∣ y) (n : ℕ) :
    ∀ y, a ^ n ∣ x * y → a ^ n ∣ y := by
  induction n with
  | zero => intro y _; simp
  | succ n ih =>
    rintro y ⟨c, hc⟩
    obtain ⟨z, rfl⟩ := h1 y ⟨a ^ n * c, by rw [hc]; ring⟩
    have : x * z = a ^ n * c := sub_eq_zero.1 (tf _ (by linear_combination hc))
    rw [pow_succ']
    exact mul_dvd_mul_left a (ih z ⟨c, this⟩)

section

variable {N M : Type} [CommRing N] [CommRing M] (ι : N →+* M) (p : ℕ)

theorem near_pow (near : ∀ m : M, ∃ y c, m - ι y = p * c) (n : ℕ) : ∀ m : M, ∃ y c, m = ι y + (p : M) ^ n * c := by
  induction n with
  | zero => intro m; exact ⟨0, m, by simp⟩
  | succ n ih =>
    intro m
    obtain ⟨y, c, rfl⟩ := ih m
    obtain ⟨z, d, h⟩ := near c
    refine ⟨y + (p : N) ^ n * z, d, ?_⟩
    rw [map_add, map_mul, map_pow, map_natCast]
    linear_combination (p : M) ^ n * h

theorem dvd_pow (tf : ∀ y : M, p * y = 0 → y = 0) (dvd : ∀ y m, ι y = p * m → (p : N) ∣ y) (n : ℕ) :
    ∀ y m, ι y = (p : M) ^ n * m → (p : N) ^ n ∣ y := by
  induction n with
  | zero => intro y _ _; simp
  | succ n ih =>
    intro y m h
    obtain ⟨z, rfl⟩ := dvd y ((p : M) ^ n * m) (by rw [h]; ring)
    rw [map_mul, map_natCast] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih z m (sub_eq_zero.1 (tf _ (by linear_combination h))))

theorem descend (near : ∀ m : M, ∃ y c, m - ι y = p * c) (tf : ∀ y : M, p * y = 0 → y = 0)
    (dvd : ∀ y m, ι y = p * m → (p : N) ∣ y) (n : ℕ) (a x : N) (h : ι a ∈ Ideal.span {ι x, (p : M) ^ n}) :
    ∃ y z, a = x * y + (p : N) ^ n * z := by
  obtain ⟨r, s, h⟩ := Ideal.mem_span_pair.1 h
  obtain ⟨y, c, rfl⟩ := near_pow ι p near n r
  obtain ⟨z, hz⟩ := dvd_pow ι p tf dvd n (a - x * y) (s + c * ι x) (by rw [map_sub, map_mul, ← h]; ring)
  exact ⟨y, z, by rw [← hz]; ring⟩

end

section

variable {W N : Type} [CommRing W] [CommRing N] [Algebra W N] (p : ℕ) (ξ : W) (u : N)

theorem expand (hs : Function.Surjective (aeval u : W[X] →ₐ[W] N)) (hξ : p * (1 - u) = algebraMap W N ξ) (k : ℕ) :
    ∀ z : N, ∃ w y, (p : N) ^ k * z = algebraMap W N w + (1 - u) ^ k * y := by
  induction k with
  | zero => intro z; exact ⟨0, z, by simp⟩
  | succ k ih =>
    intro z
    obtain ⟨P, rfl⟩ := hs z
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := 1) (p := P)
    have h := congrArg (aeval u) hQ
    rw [map_sub, map_mul, map_sub, aeval_C, aeval_X, C_1, map_one] at h
    obtain ⟨w, y, hy⟩ := ih (aeval u Q)
    refine ⟨(p : W) ^ (k + 1) * P.eval 1 - ξ * w, -(p * y), ?_⟩
    rw [map_sub, map_mul, map_mul, map_pow, map_natCast, ← hξ]
    linear_combination (p : N) ^ (k + 1) * h - p * (1 - u) * hy

theorem clear (hs : Function.Surjective (aeval u : W[X] →ₐ[W] N)) (hξ : p * (1 - u) = algebraMap W N ξ) (z : N) :
    ∃ (m : ℕ) (w : W), (p : N) ^ m * z = algebraMap W N w := by
  obtain ⟨P, rfl⟩ := hs z
  induction P using Polynomial.induction_on with
  | C a => exact ⟨0, a, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨m, w, h⟩ := hP
    obtain ⟨m', w', h'⟩ := hQ
    refine ⟨m + m', (p : W) ^ m' * w + (p : W) ^ m * w', ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast, ← h, ← h']
    ring
  | monomial n a ih =>
    obtain ⟨m, w, h⟩ := ih
    refine ⟨m + 1, w * (p - ξ), ?_⟩
    rw [pow_succ X, ← mul_assoc, map_mul, aeval_X, map_mul (algebraMap W N), map_sub, map_natCast, ← h, ← hξ]
    ring

theorem mem_span (hs : Function.Surjective (aeval u : W[X] →ₐ[W] N)) (hξ : p * (1 - u) = algebraMap W N ξ)
    (inj : Function.Injective (algebraMap W N)) (k n : ℕ) (reg : ∀ b, ξ ^ k ∣ p * b → ξ ^ k ∣ b) (a : W) (y z : N)
    (h : algebraMap W N a = (1 - u) ^ k * y + (p : N) ^ n * z) : (p : W) ^ k * a ∈ Ideal.span {ξ ^ k, (p : W) ^ n} := by
  have reg' : ∀ (m : ℕ) b, ξ ^ k ∣ (p : W) ^ m * b → ξ ^ k ∣ b := by
    intro m
    induction m with
    | zero => intro b hb; simpa using hb
    | succ m ih => intro b hb; exact ih b (reg _ (by rwa [← mul_assoc, ← pow_succ']))
  obtain ⟨w, y', hw⟩ := expand p ξ u hs hξ k z
  obtain ⟨m, v, hv⟩ := clear p ξ u hs hξ ((p : N) ^ k * y + (p : N) ^ n * y')
  obtain ⟨c, hc⟩ := reg' (m + k) ((p : W) ^ k * a - (p : W) ^ n * w) ⟨v, inj (by
    simp only [map_sub, map_mul, map_pow, map_natCast, ← hv, ← hξ, h, mul_pow]
    linear_combination (p : N) ^ (m + k) * (p : N) ^ n * hw)⟩
  exact Ideal.mem_span_pair.2 ⟨c, w, by linear_combination -hc⟩

end

theorem sub_one_dvd {O : Type} [CommRing O] [IsDomain O] (p : ℕ) (ζ : O) (h : ζ ^ p = 1) (h1 : ζ ≠ 1) : ζ - 1 ∣ (p : O) := by
  have h0 : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
    have := mul_geom_sum ζ p
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  have : (p : O) = -∑ i ∈ Finset.range p, (ζ ^ i - 1) := by simp [Finset.sum_sub_distrib, h0]
  rw [this, dvd_neg]
  exact Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one ζ i

theorem cancel {W : Type} [CommRing W] {a μ ξ c d : W} (h : μ * c = a - d * ξ) (J : Ideal W) (k e : ℕ) (hk : ξ ^ k ∈ J) (b : W)
    (hb : μ ^ e * b ∈ J) : a ^ (k * e) * b ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hk hb ⊢
  have h1 : Ideal.Quotient.mk J μ ∣ Ideal.Quotient.mk J (a ^ k) := by
    have := map_dvd (Ideal.Quotient.mk J) ((Dvd.intro _ h).trans (sub_dvd_pow_sub_pow a (d * ξ) k))
    rwa [map_sub, mul_pow, map_mul, hk, mul_zero, sub_zero] at this
  obtain ⟨s, hs⟩ := pow_dvd_pow_of_dvd h1 e
  rw [map_mul, map_pow] at hb
  rw [pow_mul, map_mul, map_pow, hs, mul_right_comm, hb, zero_mul]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.MaxRing
