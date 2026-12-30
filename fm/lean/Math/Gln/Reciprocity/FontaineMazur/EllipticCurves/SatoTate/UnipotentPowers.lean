import Mathlib

open Matrix PadicInt

namespace FontaineMazurTheory.Elliptic

private theorem expand {R A : Type} [CommRing R] [Ring A] [Algebra R A] {N : A} {δ : R} (h : N * N = δ • 1) (n : ℕ) :
    ∃ x y : R, (1 + N) ^ n = (1 + n.choose 2 * δ + δ ^ 2 * x) • 1 + (n + n.choose 3 * δ + δ ^ 2 * y) • N := by
  induction n with
  | zero => exact ⟨0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨x, y, eq⟩ := ih
    refine ⟨x + n.choose 3 + δ * y, x + y, ?_⟩
    rw [pow_succ, eq, mul_add, mul_one, add_mul, smul_mul_assoc, smul_mul_assoc, h, one_mul, Nat.choose_succ_succ', Nat.choose_succ_succ',
      Nat.choose_one_right]
    push_cast
    module

variable {ℓ n : ℕ} [hℓ : Fact ℓ.Prime]

theorem toZMod_eq_zero {x : ℤ_[ℓ]} : x.toZMod = 0 ↔ (ℓ : ℤ_[ℓ]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private theorem exists_inverse {x : ℤ_[ℓ]} (h : x.toZMod ≠ 0) : ∃ y, x * y = 1 := by
  rw [Ne, ← RingHom.mem_ker, ker_toZMod, IsLocalRing.notMem_maximalIdeal] at h
  exact h.exists_right_inv

private theorem one_add_pow (large : 3 < ℓ) {A : Type} [Ring A] [Algebra ℤ_[ℓ] A] {N : A} {δ : ℤ_[ℓ]} (h : N * N = (ℓ * δ) • 1) (ne : n ≠ 0) :
    ∃ c y : ℤ_[ℓ], c * y ≠ 0 ∧ (1 + N) ^ n = c • (1 + y • N) := by
  induction n using Nat.recOnMul generalizing N δ with
  | zero => exact absurd rfl ne
  | one => exact ⟨1, 1, by simp⟩
  | prime p prime =>
    obtain ⟨x, y, eq⟩ := expand h p
    obtain ⟨u, hu⟩ := exists_inverse (ℓ := ℓ) (x := 1 + p.choose 2 * (ℓ * δ) + (ℓ * δ) ^ 2 * x) (by simp)
    refine ⟨1 + p.choose 2 * (ℓ * δ) + (ℓ * δ) ^ 2 * x, u * (p + p.choose 3 * (ℓ * δ) + (ℓ * δ) ^ 2 * y), fun zero => ?_,
      by rw [eq, smul_add, smul_smul, ← mul_assoc _ u, hu, one_mul]⟩
    rw [← mul_assoc _ u, hu, one_mul] at zero
    obtain rfl : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ.out prime).1 ((ZMod.natCast_eq_zero_iff ..).1 (by simpa using congrArg toZMod zero))
    obtain ⟨k, hk⟩ := prime.dvd_choose_self three_ne_zero large
    have : 1 + ℓ * (k * δ + δ ^ 2 * y) = 0 :=
      mul_left_cancel₀ (Nat.cast_ne_zero.2 ne) (by rw [hk] at zero; push_cast at zero; linear_combination zero)
    simpa using congrArg toZMod this
  | mul a b first second =>
    obtain ⟨c, y, hc, eq⟩ := first h (left_ne_zero_of_mul ne)
    obtain ⟨c', y', hc', eq'⟩ := second (N := y • N) (δ := y * y * δ) (by rw [smul_mul_smul, h]; module) (right_ne_zero_of_mul ne)
    rw [mul_ne_zero_iff] at hc hc'
    exact ⟨c ^ b * c', y' * y, by simp [hc, hc'], by rw [pow_mul, eq, smul_pow, eq', smul_smul, smul_smul]⟩

theorem exists_pow_eq_linear (large : 3 < ℓ) {A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (trace : (A.map toZMod).trace = 2) (det : (A.map toZMod).det = 1)
    (ne : n ≠ 0) : ∃ u w : ℤ_[ℓ], u ≠ 0 ∧ A ^ n = u • A + w • 1 := by
  replace trace : A.trace.toZMod = 2 := (AddMonoidHom.map_trace ..).trans trace
  replace det : A.det.toZMod = 1 := (RingHom.map_det ..).trans det
  have two : (2 : ZMod ℓ) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  obtain ⟨s, hs⟩ : ∃ s, A.trace * s = 2 := let ⟨s, hs⟩ := exists_inverse (trace ▸ two); ⟨s * 2, by rw [← mul_assoc, hs, one_mul]⟩
  have one : s.toZMod = 1 := by simpa [trace, map_ofNat, two] using congrArg toZMod hs
  obtain ⟨t, ht⟩ := exists_inverse (one ▸ one_ne_zero)
  obtain ⟨δ, hδ⟩ := (toZMod_eq_zero (x := 1 - s ^ 2 * A.det)).1 (by simp [one, det])
  obtain ⟨c, y, hc, eq⟩ := one_add_pow large (N := s • A - 1) (δ := δ) (by
    rw [← hδ, det_fin_two]
    rw [trace_fin_two] at hs
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> grind) ne
  refine ⟨t ^ n * (c * y) * s, t ^ n * c * (1 - y),
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul_eq_one ht)) hc) (left_ne_zero_of_mul_eq_one ht), ?_⟩
  calc A ^ n = t ^ n • (1 + (s • A - 1)) ^ n := by rw [add_sub_cancel, ← smul_pow, smul_smul, mul_comm, ht, one_smul]
    _ = _ := by rw [eq]; module

theorem det_commutator_ne_zero (large : 3 < ℓ) {A B : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hA : A.map toZMod = !![1, 1; 0, 1])
    (hB : B.map toZMod = !![1, 0; 1, 1]) (ne : n ≠ 0) : (A ^ n * B ^ n - B ^ n * A ^ n).det ≠ 0 := by
  obtain ⟨u, w, hu, eq⟩ := exists_pow_eq_linear large (A := A) (by norm_num [hA]) (by simp [hA]) ne
  obtain ⟨u', w', hu', eq'⟩ := exists_pow_eq_linear large (A := B) (by norm_num [hB]) (by simp [hB]) ne
  have : A ^ n * B ^ n - B ^ n * A ^ n = (u * u') • (A * B - B * A) := by
    simp only [eq, eq', add_mul, mul_add, smul_mul_smul, one_mul, mul_one]; module
  rw [this, det_smul]
  refine mul_ne_zero (by simp [hu, hu']) fun zero => ?_
  replace zero := congrArg toZMod zero
  rw [RingHom.map_det, map_sub, _root_.map_mul, _root_.map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hA, hB] at zero
  simp [det_fin_two] at zero

end FontaineMazurTheory.Elliptic
