import Gln.Reciprocity.FontaineMazur.Fibres.PrimesInShortIntervals

open Real Filter Topology

namespace FontaineMazurTheory.Fibres

structure Parameters (C : ℕ) (M γ θ Γ r : ℝ) : Prop where
  one_le : 1 ≤ M
  pos : 0 < θ
  le_radius : 2 * θ ≤ r
  radius_le : 60 * M ^ 2 * r ≤ 1
  log_le : log M + 2 ≤ Γ
  small : Γ * θ ≤ 1 / 100
  const_le : C * θ ≤ 1
  conductor : C * (γ - log θ) ≤ Γ
  spread : ∀ {x₀}, 1 ≤ θ ^ 60 * exp x₀ → Spread (θ ^ 2) x₀ ∧ log M + 1 ≤ x₀
  sq_le : 40 * (2 * M * Γ) ^ 2 * θ ≤ 1
  error : (2 * M * Γ) ^ 2 * (2000 * Γ ^ 2 * θ * (C + 1) / r) + 12 * (2 * M * Γ) * (60 * M ^ 2 * r) ≤ 1 / M

theorem eventually_parameters (C : ℕ) : ∀ᶠ M : ℝ in atTop, ∀ γ, 2 ≤ γ → γ ≤ M →
    Parameters C M γ (M ^ 20)⁻¹ (20 * (C + 1) * (γ + log M)) (M ^ 7)⁻¹ := by
  obtain ⟨B, hB, spread⟩ := exists_spread
  have ev (c : ℝ) (k : ℕ) : ∀ᶠ M : ℝ in atTop, c / M ^ (k + 1) ≤ 1 :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop k.succ_ne_zero)).eventually_le_const one_pos
  filter_upwards [eventually_ge_atTop 3, ev 2 12, ev 60 4, ev (4000 * (C + 1)) 18, ev C 19, ev B 19,
    ev (40 * (80 * (C + 1)) ^ 2) 15, ev (4000 * 80 ^ 2 * 40 ^ 2 * (C + 1) ^ 5) 5, ev (1440 * 80 * (C + 1)) 1]
    with M hM e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ γ hγ le
  have pos : 0 < M := by linarith
  have l : 1 ≤ log M := (le_log_iff_exp_le pos).2 (by linarith [exp_one_lt_d9])
  have C0 : (0 : ℝ) ≤ C := C.cast_nonneg
  have logθ : log (M ^ 20)⁻¹ = -(20 * log M) := by simp
  generalize hΓ : 20 * (C + 1 : ℝ) * (γ + log M) = Γ
  have Γ0 : 0 ≤ Γ := by rw [← hΓ]; positivity
  have up : Γ ≤ 40 * (C + 1) * M := by nlinarith [log_le_sub_one_of_pos pos]
  refine ⟨by linarith, by positivity, ?_, le_of_eq_of_le (by field_simp) e₂, by nlinarith, ?_, e₄,
    by rw [logθ]; nlinarith, fun {x₀} h => ?_, ?_, ?_⟩
  · calc _ = 2 / M ^ 13 * (M ^ 7)⁻¹ := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) e₁
  · calc _ ≤ 40 * (C + 1) * M * (M ^ 20)⁻¹ := by gcongr
      _ = 4000 * (C + 1) / M ^ 19 / 100 := by field_simp; ring
      _ ≤ _ := by gcongr
  · have θ0 : 0 < (M ^ 20)⁻¹ := by positivity
    replace e₅ : B * (M ^ 20)⁻¹ ≤ 1 := e₅
    generalize (M ^ 20)⁻¹ = θ at *
    constructor
    · refine spread (by positivity) (le_of_mul_le_mul_left (le_trans ?_ h) (by positivity))
      calc _ = (B * θ) ^ 20 := by field_simp
        _ ≤ 1 := pow_le_one₀ (by positivity) e₅
    · have := log_nonneg h
      rw [log_mul (by positivity) (by positivity), log_pow, logθ, log_exp] at this
      push_cast at this
      linarith
  · calc _ ≤ 40 * (2 * M * (40 * (C + 1) * M)) ^ 2 * (M ^ 20)⁻¹ := by gcongr
      _ = _ := by field_simp; ring
      _ ≤ _ := e₆
  · calc _ ≤ (2 * M * (40 * (C + 1) * M)) ^ 2 *
          (2000 * (40 * (C + 1) * M) ^ 2 * (M ^ 20)⁻¹ * (C + 1) / (M ^ 7)⁻¹) +
          12 * (2 * M * (40 * (C + 1) * M)) * (60 * M ^ 2 * (M ^ 7)⁻¹) := by gcongr
      _ = (4000 * 80 ^ 2 * 40 ^ 2 * (C + 1) ^ 5 / M ^ 6 + 1440 * 80 * (C + 1) / M ^ 2) / 2 / M := by
          field_simp; ring
      _ ≤ (1 + 1) / 2 / M := by gcongr
      _ = _ := by norm_num

namespace Parameters

variable {C : ℕ} {M γ θ Γ r : ℝ} (h : Parameters C M γ θ Γ r)
include h

theorem two_le : 2 ≤ Γ := by linarith [h.log_le, log_nonneg h.one_le]

theorem mesh_le : θ ≤ 1 / 200 := by nlinarith [h.two_le, h.small, h.pos]

theorem radius_pos : 0 < r := by linarith [h.pos, h.le_radius]

theorem radius_le_one : r ≤ 1 := by nlinarith [h.radius_le, h.radius_pos, one_le_pow₀ (n := 2) h.one_le]

theorem log_lt {x₀ : ℝ} (far : 1 ≤ θ ^ 60 * exp x₀) {p : ℕ} (le : p ≤ M) : log p < x₀ := by
  have := (h.spread far).2
  rcases p.eq_zero_or_pos with rfl | pos
  · simp only [Nat.cast_zero, log_zero]; linarith [log_nonneg h.one_le]
  · linarith [log_le_log (mod_cast pos) le]

end Parameters

theorem exp_le_three_mul_exp {x y : ℝ} (h : x ≤ 1 + y) : exp x ≤ 3 * exp y :=
  calc _ ≤ exp 1 * exp y := by rw [← exp_add]; gcongr
    _ ≤ _ := by gcongr; linarith [exp_one_lt_d9]

end FontaineMazurTheory.Fibres
