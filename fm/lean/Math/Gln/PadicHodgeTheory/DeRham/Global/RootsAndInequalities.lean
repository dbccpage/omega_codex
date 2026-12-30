import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Gluing

noncomputable section

namespace GlobalDeRham

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem pRoots_pow (n : ℕ) : (DeRhamLocal.pRoots ℓ).1 n ^ ℓ ^ n = ℓ := by
  have e : (DeRhamLocal.pRoots ℓ).1 (0 + n) ^ ℓ ^ n = (DeRhamLocal.pRoots ℓ).1 0 :=
    Perfection.coeffMonoidHom_pow_p_pow' (DeRhamLocal.pRoots ℓ) 0 n
  rwa [zero_add, DeRhamLocal.pRoots_zero] at e

theorem isSmall_root (j : ℕ) : DeRhamLocal.IsSmall (WittVector.teichmuller ℓ (DeRhamLocal.rt j (DeRhamLocal.pF ℓ))) := by
  have small : ¬ IsUnit (DeRhamLocal.pF ℓ) := by
    rw [DeRhamLocal.flat_isUnit_iff, DeRhamLocal.tiltNorm_pFlat]
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)).ne
  rintro (_ | n) h
  · rw [WittVector.teichmuller_coeff_zero] at h
    exact small (DeRhamLocal.root_pow₂ j (DeRhamLocal.pF ℓ) ▸ h.pow _)
  · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos] at h
    exact small (isUnit_of_dvd_unit (dvd_zero _) h)

open Polynomial in
theorem exists_root {Ω L : Type} [Field Ω] [IsAlgClosed Ω] [Field L] (e : Ω →+* L) {n : ℕ} (pos : 0 < n) (q : ℕ) {y : L}
    (h : y ^ n = q) : ∃ a : NumberField.RingOfIntegers Ω, e a = y := by
  have mem : y ∈ ((X ^ n - C (q : Ω)).map e).roots := by
    rw [mem_roots ((monic_X_pow_sub_C _ pos.ne').map e).ne_zero]
    simp [h]
  rw [(IsAlgClosed.splits _).roots_map] at mem
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 mem
  have root : a ^ n = q := e.injective (by rw [map_pow, h, map_natCast])
  exact ⟨⟨a, IsIntegral.of_pow pos (by rw [root]; exact isIntegral_algebraMap (R := ℤ) (x := q) |> fun h => by simpa using h)⟩, rfl⟩

variable (ℓ) in
def bound (k c : ℕ) : ℕ := ℓ ^ (2 * ((3 + k + ℓ * k) * k) + c)

omit [Fact ℓ.Prime] in
theorem precision_le (k : ℕ) : 8 * k * ℓ ^ k ≤ 2 ^ (3 + k + ℓ * k) := by
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ k.lt_two_pow_self.le) (Nat.pow_le_pow_left ℓ.lt_two_pow_self.le _)

theorem mul_le_bound (k : ℕ) {c i : ℕ} (h : i ≤ ℓ ^ c) : 4 ^ ((3 + k + ℓ * k) * k) * i ≤ bound ℓ k c := by
  rw [bound, pow_add, pow_mul ℓ 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le 2) _) h

theorem le_bound (k : ℕ) {c i : ℕ} (h : i ≤ ℓ ^ c) : i ≤ bound ℓ k c :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans (mul_le_bound k h)

theorem log_bound_le (r c : ℕ) : ∀ᶠ k : ℕ in Filter.atTop, ((1 + Nat.log ℓ (bound ℓ (r * k) (c * k))) * 2 : ℝ) ≤
    (1 + (2 * ((3 + r + ℓ * r) * r) + c)) * 2 * (k : ℝ) ^ 2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with k one
  rw [bound, Nat.log_pow (Nat.Prime.one_lt Fact.out)]
  push_cast
  linear_combination (2 * (k + 1) + 12 * r * k + 2 * c * k : ℝ) * one

omit [Fact ℓ.Prime] in
theorem linear_le (a b r : ℕ) : ∀ᶠ k : ℕ in Filter.atTop,
    2 ^ 20 * (((a : ℝ) + b) * (r * k : ℕ) * ℓ + 1) ≤ (k : ℝ) ^ 2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 ^ 20 * (((a : ℝ) + b) * r * ℓ + 1) : ℝ)] with k one large
  rw [Nat.cast_mul]
  linear_combination (k : ℝ) * large + 2 ^ 20 * one

omit [Fact ℓ.Prime] in
theorem log_card_le (r k : ℕ) : Real.log (Nat.card (ZMod (ℓ ^ (r * k)))) ≤ r * Real.log ℓ * (k + 1) := by
  rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_right_comm]
  gcongr
  linarith

end GlobalDeRham
