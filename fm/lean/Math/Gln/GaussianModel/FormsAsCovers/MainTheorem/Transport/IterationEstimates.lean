import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.CodePigeonhole

namespace FormsAsCovers.Summit.Transport
open Filter Real Topology

theorem eventually_pow_le {r a : ℝ} (one : 1 < r) (pos : 0 < a) (s : ℕ) : ∀ᶠ i : ℕ in atTop, (i : ℝ) ^ s ≤ a * r ^ i :=
  ((tendsto_pow_const_div_const_pow_of_one_lt s one).eventually_le_const pos).mono fun _ => (div_le_iff₀ (by positivity)).1

theorem eventually_rounds {κ ε : ℝ} (κ0 : 0 < κ) (ε0 : 0 < ε) (A : ℝ) (j C : ℕ) : ∀ᶠ L : ℝ in atTop, ∃ k ℓ : ℕ, 2 ≤ ℓ ∧ (8 : ℝ) ^ k ≤ 2 ^ ℓ ∧ L ^ j / 2 ^ k ≤ ε ∧
    (ℓ ^ C) ^ k * L ^ j * (8 ^ k * (2 ^ ℓ)⁻¹ : ℝ) ^ κ ≤ ε ∧ A * (2 ^ ℓ * 2 ^ (k * ℓ ^ C)) ≤ exp (κ * L) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt A one_lt_two
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ε⁻¹ one_lt_two
  let K (i : ℕ) := (i + 1) * j + M + i
  obtain ⟨s, poly⟩ : Rate.Match.Poly fun i => N + (K i ^ 2 + K i * (K i ^ 2) ^ C) := by unfold K; fun_prop
  have big : Tendsto K atTop atTop := tendsto_atTop_mono (fun _ => le_add_self) tendsto_id
  obtain ⟨i₀, h⟩ := eventually_atTop.1 <| (eventually_ge_atTop 3).and <| (eventually_pow_le one_lt_two κ0 s).and <|
    big.eventually (eventually_pow_le (one_lt_rpow one_lt_two κ0) (a := (2 * 8 ^ κ)⁻¹) (by positivity) (2 * C))
  filter_upwards [eventually_ge_atTop (2 ^ i₀), eventually_ge_atTop 1] with L low one
  obtain ⟨i, lo, hi⟩ := exists_nat_pow_near one one_lt_two
  obtain ⟨three, slow, fast⟩ := h i (Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ one_lt_two).1 (low.trans_lt hi)))
  have power : L ^ j ≤ ε * 2 ^ K i := by
    grw [hi, ← pow_mul, ← inv_mul_le_iff₀ ε0, hM, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by unfold K; omega)
  replace poly := poly i (by omega)
  replace three : 3 ≤ K i := le_add_left three
  dsimp only at poly
  generalize K i = k at *
  refine ⟨k, k ^ 2, by nlinarith, by rw [sq, pow_mul]; gcongr; grw [← three] <;> norm_num, (div_le_iff₀ (by positivity)).2 power, ?_, ?_⟩
  · have e : (8 ^ k * (2 ^ k ^ 2)⁻¹ : ℝ) ^ κ = (8 ^ κ / (2 ^ κ) ^ k) ^ k := by
      rw [rpow_pow_comm zero_le_two, ← div_rpow (by simp) (by simp), rpow_pow_comm (by positivity), div_pow, ← pow_mul, sq, div_eq_mul_inv]
    grw [e, power, Nat.cast_pow, ← pow_mul _ 2, fast, mul_left_comm, mul_assoc, ← mul_pow, ← mul_pow]
    exact mul_le_of_le_one_right ε0.le (pow_le_one₀ (by positivity) (le_of_eq (by field_simp)))
  · grw [hN, ← pow_add, ← pow_add, poly, ← lo, ← slow, ← Nat.cast_pow, ← exp_one_pow]
    exacts [pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) _, one_le_two]

end FormsAsCovers.Summit.Transport
