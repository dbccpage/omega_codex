import Mathlib

open Set Filter Topology MeasureTheory
noncomputable section
namespace FontaineMazurTheory.Heights

theorem eventually_mul_pow_le_exp (c : ℝ) (n : ℕ) {d : ℝ} (pos : 0 < d) :
    ∀ᶠ L : ℕ in atTop, c * (L : ℝ) ^ n ≤ Real.exp (L / d) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (((isLittleO_pow_exp_pos_mul_atTop n (inv_pos.2 pos)).const_mul_left c).bound one_pos)] with L h
  exact (le_abs_self _).trans (by simpa [div_eq_inv_mul] using h)

theorem eventually_le_cast (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ N :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop c

theorem eventually_div_le (c : ℝ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ L : ℕ in atTop, c / L ≤ ε :=
  (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const pos

theorem eventually_comp_ten_mul {P : ℕ → Prop} (h : ∀ᶠ L in atTop, P L) : ∀ᶠ L in atTop, P (10 * L) :=
  (tendsto_id.const_mul_atTop' (by norm_num)).eventually h

theorem eventually_of_unequal_steps {P : ℕ → ℝ → ℝ → Prop} {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 < c)
    (mono : ∀ L t e e', P L t e → e ≤ e' → P L t e') (start : ∀ e > 0, ∀ᶠ L in atTop, P L 0 e)
    (step : ∀ᶠ L : ℕ in atTop, ∀ t ≥ 0, ∀ k ∈ Ioc (0 : ℝ) 1, t + k ≤ σ → ∀ e, P (10 * L) t e →
      P L (t + k) (e + c * (k ^ 2 * Real.log L + 1 / L))) : ∀ e > 0, ∀ᶠ L in atTop, P L σ e := by
  intro e pos
  have cont : Continuous fun θ : ℝ => c * θ * σ := by fun_prop
  obtain ⟨θ, hθ, small, lt⟩ := (((cont.tendsto' 0 0 (by simp)).eventually_lt_const
    (show 0 < e / 3 by positivity)).and (eventually_lt_nhds one_pos)).exists_gt
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨L₀, h⟩ := eventually_atTop.1 ((start (e / 3) (by positivity)).and
    (step.and ((logs.eventually_ge_atTop 1).and (eventually_gt_atTop 0))))
  have base (L) (le : L₀ ≤ L) : P L 0 (e / 3 + c * θ * 0 + 2 * c / L) :=
    mono _ _ _ _ (h L le).1 (by rw [mul_zero, add_zero]; exact le_add_of_nonneg_right (by positivity))
  have key (s : ℕ) : ∀ L ≥ L₀, ∀ t ∈ Icc 0 σ,
      9 * t + θ * Real.log (Real.log L) ≤ θ * Real.log (Real.log (10 ^ s * L : ℕ)) →
      P L t (e / 3 + c * θ * t + 2 * c / L) := by
    induction s with
    | zero =>
      intro L le t ht short
      rw [pow_zero, one_mul] at short
      obtain rfl : t = 0 := by linarith [ht.1]
      exact base L le
    | succ s ih =>
      intro L le t ht short
      obtain ⟨-, step, (big : 1 ≤ Real.log L), Lpos⟩ := h L le
      rcases ht.1.eq_or_lt with rfl | tpos
      · exact base L le
      obtain ⟨k, hk⟩ : ∃ k, k = min t (θ / Real.log L) := ⟨_, rfl⟩
      have kpos : 0 < k := by rw [hk]; positivity
      have kt : k ≤ t := hk.trans_le (min_le_left ..)
      have kθ : k * Real.log L ≤ θ := (le_div_iff₀ (by positivity)).1 (hk.trans_le (min_le_right ..))
      have before : P (10 * L) (t - k) (e / 3 + c * θ * (t - k) + 2 * c / (10 * L : ℕ)) := by
        rcases min_choice t (θ / Real.log L) with eq | eq <;> rw [eq] at hk
        · rw [hk, sub_self]; exact base _ (by omega)
        refine ih _ (by omega) _ ⟨by linarith, by linarith [ht.2]⟩ ?_
        rw [← mul_assoc, ← pow_succ]
        have ten : Real.log (10 * L : ℕ) = Real.log 10 + Real.log L := by
          push_cast; exact Real.log_mul (by norm_num) (by positivity)
        have h1 : Real.log (Real.log (10 * L : ℕ)) - Real.log (Real.log L) ≤ 9 / Real.log L := by
          rw [ten, ← Real.log_div (by positivity) (by positivity)]
          refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
          rw [div_sub_one (by positivity)]
          gcongr
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
        linear_combination short + θ * h1 - 9 * hk
      have := step (t - k) (by linarith) k ⟨kpos, by nlinarith⟩ (by linarith [ht.2]) _ before
      rw [sub_add_cancel] at this
      refine mono _ _ _ _ this ?_
      push_cast
      have spare : 0 ≤ c / L := by positivity
      linear_combination c * k * kθ + 4 / 5 * spare
  filter_upwards [eventually_ge_atTop L₀, eventually_div_le (2 * c) (show 0 < e / 3 by positivity)]
    with L le err
  obtain ⟨s, hs⟩ := ((((Real.tendsto_log_atTop.comp logs).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < 10 by norm_num)).atTop_mul_const'
      (h L le).2.2.2)).const_mul_atTop hθ).eventually_ge_atTop (9 * σ + θ * Real.log (Real.log L))).exists
  exact mono _ _ _ _ (key s L le σ ⟨hσ, le_rfl⟩ hs) (by linarith)

end FontaineMazurTheory.Heights
