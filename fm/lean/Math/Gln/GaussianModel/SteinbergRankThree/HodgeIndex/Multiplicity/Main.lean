import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Multiplicity.RadiusDecrease

noncomputable section

namespace SteinbergRankThree.Hodge.Points
open GaussianFoundations GaussianFoundations.Galois Maass Letters Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Polarised Ω} (P : Points V.const V.field) {δ : ℝ}

theorem saves_pow_of_room {h θ μ ν : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 10) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (μ0 : 0 ≤ μ) (small : 4 * μ < h ^ 2) (μν : μ < ν)
    (room : ν - μ < 1 - (1 + h) * (θ + 2 * (1 + 10 * h) ^ 2) / 3 * μ) (d : 0 < δ) : ∀ᶠ r : ℕ in atTop, ∃ M ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ ε > 0, ∃ Λ ≥ 0,
    ∀ (X : Sys Ω) (b) (κ s u : ℝ), 0 < κ → 0 < s → 0 < u → X.Over V.const V.field → P.IsWeight b s M κ Λ → b X ≤ κ →
      (1 - M⁻¹) * u ≤ X.hull V.const u → ¬P.VanishingCodimGe X s (M * κ * s ^ 2) (Λ * κ * s ^ 2) (θ * κ * s ^ 2) →
        r * (κ * s ^ 2) ≤ ν * u → P.Saves (X ^ n) (n * s) r ((1 - δ) * r * X.rank ^ n) (ε * X.rank ^ n) := by
  have ν0 := μ0.trans_lt μν
  have big {a} (p : 0 < a) (c : ℝ) : ∀ᶠ x in atTop, c ≤ a * x := (tendsto_id.const_mul_atTop p).eventually_ge_atTop c
  obtain ⟨g, g0, small, room⟩ : ∃ g > 0, g + 4 * μ < h ^ 2 ∧
      (1 + 24 * g) * (ν * (1 + g) - μ) < 1 - (1 + h) * (θ + 2 * (1 + 10 * h) ^ 2) / 3 * μ - 7 * g :=
    Eventually.exists_gt (.and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith))
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)))
  have gh : g ≤ h := by nlinarith only [small, μ0, h0, h1]
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_div_const (show 0 < ν * (1 + g) by positivity)).eventually
    ((eventually_ge_atTop (2 ^ 2)).and (big (sub_pos.2 room) ((2 / g) ^ 2 + (1 + 24 * g))))] with r ⟨ρ2, large⟩
  obtain ⟨ρ, ρ0, e⟩ : ∃ ρ ≥ 0, r / (ν * (1 + g)) = ρ ^ 2 := ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).symm⟩
  rw [e] at ρ2 large
  rw [div_eq_iff (by positivity)] at e
  replace ρ2 := le_of_sq_le_sq ρ2 ρ0
  obtain ⟨C, C1, hC⟩ := ((eventually_ge_atTop 1).and (big g0 (ρ ^ 2 * (1 + g)))).exists
  obtain ⟨M, M1, hM, gM⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop ((C / g) ^ 2)).and (big g0 1))).exists
  obtain ⟨j, sum⟩ := Nat.exists_eq_add_of_le' (Nat.floor_le_of_le (a := μ * ρ ^ 2) (n := r)
    (by grw [e, μν, ← le_of_lt g0]; linarith))
  refine ⟨M, M1, ?_⟩
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually (big (a := δ / (3 * (j + 1))) (by positivity) (C ^ 4 / g ^ 2))]
    with n n2 long ε ε0
  have r0 : (0 : ℝ) < r := by rw [e]; positivity
  have ε₁ : 0 < ε / (r * 5 ^ n) := by positivity
  obtain ⟨Λ, Λ0, hΛ, θΛ⟩ := ((eventually_gt_atTop 0).and ((big ε₁ (g * (C / g) ^ 2)).and (big ε₁ θ))).exists
  refine ⟨Λ, Λ0.le, fun X b κ s u κ0 s0 u0 x w bX full cheap mass => ?_⟩
  have S := Scale.of_weight (U := ρ ^ 2 * ((κ + g * κ) * s ^ 2)) w g0 (gh.trans h1) C1 ε₁ n2 s0 (by positivity) κ0 long
    (by grw [← le_self_pow₀ C1 two_ne_zero, ← hC]; linarith) hM hΛ
  refine (S.packs_pow (m := ⌊μ * ρ ^ 2⌋₊) (r := j) x (by grw [bX]) rfl ?_ ρ2 h0 h1 θ0 θ1 μ0 small.le
    (.family_of_not_vanishingCodimGe cheap s0 (by positivity) (by positivity) (by grw [← le_of_lt g0]; linarith) (by grw [θ1, gM, gh]; linarith) (by grw [θΛ]; linarith))
    (Nat.floor_le (by positivity)) ?_).mono sum.ge (le_of_eq ?_) (le_of_eq ?_)
  · have le : ρ ^ 2 * ((κ + g * κ) * s ^ 2) ≤ u := le_of_mul_le_mul_left (by rw [e] at mass; linarith) ν0
    have p := S.U_pos
    generalize ρ ^ 2 * ((κ + g * κ) * s ^ 2) = U at le p
    have := X.mul_hull_le (k := V.const) u0.le (div_pos p u0).le ((div_le_one u0).2 le)
    grw [div_mul_cancel₀ _ u0.ne', ← full, (inv_le_iff_one_le_mul₀ (by positivity)).2 gM] at this
    exact le_trans (le_of_eq (by field_simp)) this
  · rw [sum, Nat.cast_add] at e
    grw [show j ≤ ρ ^ 2 * (ν * (1 + g) - μ) + 1 by linarith [Nat.lt_floor_add_one (μ * ρ ^ 2)]]
    linarith
  all_goals rw [← sum, Sys.rank_pow]; field_simp

theorem saves_pow (d : 0 < δ) : ∀ᶠ r : ℕ in atTop, ∃ M ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ ε > 0, ∃ Λ ≥ 0, ∀ (X : Sys Ω) (b) (κ s u : ℝ),
    0 < κ → 0 < s → 0 < u → X.Over V.const V.field → P.IsWeight b s M κ Λ → b X ≤ κ → (1 - M⁻¹) * u ≤ X.hull V.const u →
      r * (κ * s ^ 2) ≤ (1 - δ) * u → P.Saves (X ^ n) (n * s) r ((1 - δ) * r * X.rank ^ n) (ε * X.rank ^ n) := by
  have l : max (1 - δ) (1 / 2) < 1 := max_lt (by linarith) (by norm_num)
  filter_upwards [P.saves_pow_of_room (ν := max (1 - δ) (1 / 2)) (by norm_num) le_rfl zero_le_one le_rfl le_rfl (by norm_num) (by positivity)
    (by linarith) d] with r ⟨M, M1, H⟩
  refine ⟨M, M1, H.mono fun n H ε e => (H ε e).imp fun Λ => .imp_right fun H X b κ s u κ0 s0 u0 x w bX full mass =>
    H X b κ s u κ0 s0 u0 x w bX full (fun dear => ?_) (mass.trans (mul_le_mul_of_nonneg_right (le_max_left ..) u0.le))⟩
  exact w.cheap x ⟨div_le_self s0.le M1, le_mul_of_one_le_right s0.le M1⟩ fun Q N A A' Y q z e a y =>
    (dear Q N A A' Y q z e a y).mono fun _ => (mul_le_mul_of_nonneg_right (by grw [bX, one_mul]) (exc_nonneg ..)).trans

theorem saves_pow_of_small_codim {θ : ℝ} (p : 0 < θ) (l : θ < 1) : ∃ γ > 0, ∀ δ > 0, ∀ᶠ r : ℕ in atTop, ∃ M ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ ε > 0, ∃ Λ ≥ 0,
    ∀ (X : Sys Ω) (b) (κ s u : ℝ), 0 < κ → 0 < s → 0 < u → X.Over V.const V.field → P.IsWeight b s M κ Λ → b X ≤ κ →
      (1 - M⁻¹) * u ≤ X.hull V.const u → ¬P.VanishingCodimGe X s (M * κ * s ^ 2) (Λ * κ * s ^ 2) (θ * κ * s ^ 2) →
        r * (κ * s ^ 2) ≤ (1 + γ) * u → P.Saves (X ^ n) (n * s) r ((1 - δ) * r * X.rank ^ n) (ε * X.rank ^ n) := by
  obtain ⟨h, h0, h1, room⟩ : ∃ h > 0, h < 1 / 10 ∧ (1 + h) * (θ + 2 * (1 + 10 * h) ^ 2) / 3 < 1 :=
    Eventually.exists_gt (.and (eventually_lt_nhds (by norm_num)) (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)))
  obtain ⟨γ, γ0, γ1⟩ := exists_between (mul_pos (sub_pos.2 room) (show 0 < h ^ 2 / 5 by positivity))
  exact ⟨γ, γ0, fun _ => P.saves_pow_of_room (μ := h ^ 2 / 5) h0 h1.le p.le l.le (by positivity) (by nlinarith only [h0])
    (by nlinarith only [h0, h1, γ0]) (by linarith)⟩

end SteinbergRankThree.Hodge.Points
