import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Sheaves.GraphMarks
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Sheaves.HorizontalMarks
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Sheaves
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter
open AbelianMotives (Z kappa logPrime QGroup)

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} (me : X.Means) (cells : HasCells X.G)

theorem exists_mesh {ε : ℝ} (h : 0 < ε) : ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ m * δ = 1 ∧ 100 * δ ≤ ε := by
  obtain ⟨m, k⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 100)
  exact ⟨m + 1, 1 / (m + 1), by positivity, by push_cast; field_simp, by linarith⟩

theorem Large.cost {p δ c R E} (big : Large X p δ c R) (h : E ≤ R ^ 2) : R⁻¹ ^ 3 * E ≤ 1 := by
  have := big.bounds.1
  grw [h, inv_pow, inv_mul_le_one₀ (by positivity)]
  exact pow_le_pow_right₀ (by linarith [big.one]) (by simp)

include me cells

set_option maxHeartbeats 1000000 in
theorem graphSheaves (k) : GraphSheaves X k := by
  obtain ⟨d, cells⟩ := cells
  refine ⟨3 * d + 5 * k + 3, fun p ε ⟨ε0, ε1⟩ => ?_⟩
  obtain ⟨m, δ, δ0, hm, small⟩ := exists_mesh ε0
  obtain ⟨c, hc, cells⟩ := cells δ δ0 (1 / 2)
  refine ⟨δ ^ 3, by positivity, (eventually_large X p δ0 (small.trans ε1) hc).mono ?_⟩
  intro R big N S Ω _ _ M C x s H hE hC si H0 hx s0 H'
  obtain ⟨R0, ρ0, b1, b2, b3, -, -, -⟩ := big.bounds
  have x0 := R0.trans_le hx.1
  have u0 : 0 ≤ S.L.unit := measureReal_nonneg
  have E0 : 0 < S.L.E := by linarith [S.L.two_le]
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨n, A, count, a1, a2, a3, a4⟩ := cells S.L (kappa _) (Icc (Real.log (s / x) - 1 / 2) (Real.log (s / x)))
    (Real.log (s / x) - 1 / 2) (R⁻¹ / 3) measurableSet_Icc (by rw [sub_add_cancel])
    (by rw [kappa_band_eq_volume _ measurableSet_Icc]; simp) ⟨by positivity, by linarith⟩
  obtain ⟨U⟩ := graph_setup M big hC (pow_le_of_le_one δ0.le (by linarith) (by simp)) si hx s0 ⟨a1, a2, a3, a4⟩
  have ex := U.exists_fibres me hC si δ0 small ε1
  rw [show (fun ξ (γ : X.Γ) => X.mean (Real.exp ξ / s * x) (Real.exp ξ) fun u θ => C u (γ ^ 0 * θ * γ⁻¹)) =
    fun ξ => X.graph x s C (Real.exp ξ / s) by
      funext ξ γ; simp only [Colours.graph, pow_zero, one_mul, div_mul_cancel₀ _ s0.ne']] at ex
  obtain ⟨Φ, ey, ec⟩ := ex
  obtain ⟨Y, Y', so, so', sym⟩ := exists_solves (C := U.mark) U.curve U.nonneg (by linarith [U.sum_le]) (fun _ => hC.cap ..) H0
    (by positivity) δ0 hm fun _ => hC.height ..
  have H1 : 0 ≤ H' := by positivity
  have hB : 4 * (m * (n * (Real.exp (Real.log (s / x) + 1 / 4) * S.L.unit * (S.L.E / R⁻¹ ^ 3) ^ k) + H / δ)) ≤ ε * H' := by
    have u : n * S.L.unit ≤ R ^ (3 * d) := by
      rw [← div_le_one (by positivity), div_eq_mul_inv, ← inv_pow, pow_mul]
      exact le_trans (by gcongr _ * ?_ ^ d; linarith) count
    have v : (S.L.E / R⁻¹ ^ 3) ^ k ≤ R ^ (5 * k) := by
      rw [pow_mul]; gcongr ?_ ^ k; grw [hE]; exact le_of_eq (by field_simp)
    have w : 12 / δ ≤ 100 * δ * R ^ 3 := by
      rw [div_le_iff₀ δ0]
      linarith [mul_le_mul (pow_le_pow_left₀ (by norm_num) big.le_δ 2) big.one (by norm_num) (sq_nonneg _)]
    rw [eq_inv_of_mul_eq_one_left hm, Real.exp_add, Real.exp_log (by positivity)]
    calc _ = 4 * H / δ ^ 2 + 4 * Real.exp (1 / 4) / δ * (s / x * (n * S.L.unit) * (S.L.E / R⁻¹ ^ 3) ^ k) := by ring
      _ ≤ 100 * H / δ ^ 2 + 12 / δ * (s / x * R ^ (3 * d) * R ^ (5 * k)) := by
        gcongr ?_ * _ / _ + ?_ / _ * (_ * ?_ * ?_)
        exacts [by norm_num, by linarith [exp_le_three (a := 1 / 4) (by norm_num)]]
      _ ≤ 100 * δ * H' := by grw [w]; exact le_of_eq (by simp only [H']; field_simp; ring)
      _ ≤ _ := by gcongr
  have sec {Y} (so) : Φ.Sections M (R ^ (3 * d + 5 * k + 3))⁻¹ H' Y := U.sections hC si so δ0 Φ ey ec (by linarith) ε1 (by positivity)
    (by rw [← inv_pow]; exact pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)) (by linarith) (big.cost hE) H1 hB
  refine ⟨Φ, Y, Y', sec so, sec so', fun Δ hΔ => ?_⟩
  obtain ⟨e, a, b, key⟩ := sym Δ hΔ
  exact ⟨e, a, b.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hB, ε1, H1])), fun y γ g hg fix right keep near =>
    (key y γ g hg fix right keep fun _ => near ..).trans (by linarith)⟩

theorem horizontalSheaves (k) : HorizontalSheaves X k := by
  obtain ⟨d, cells⟩ := cells
  refine ⟨3, fun p ε ⟨ε0, ε1⟩ => ?_⟩
  obtain ⟨m, δ, δ0, hm, small⟩ := exists_mesh ε0
  obtain ⟨c, hc, cells⟩ := cells δ δ0 (1 / 2)
  refine ⟨δ, δ0, (eventually_large X p δ0 (small.trans ε1) hc).mono ?_⟩
  intro x big N S Ω _ _ M C hE hC si
  obtain ⟨x0, ρ0, b1, b2, -⟩ := big.bounds
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨n, A, -, a1, a2, a3, a4⟩ := cells S.L (frobLaw S x) _ (Real.log x) (x⁻¹ / 3) measurableSet_Icc subset_rfl
    (measure_ne_top _ _) ⟨by positivity, by linarith⟩
  obtain ⟨U⟩ := horizontal_setup M big hC le_rfl si ⟨a1, a2, a3, a4⟩
  have ex := U.exists_fibres me hC si δ0 small ε1
  rw [show (fun ξ (γ : X.Γ) => X.mean x (Real.exp ξ) fun u θ => C u (γ ^ 1 * θ * γ⁻¹)) =
    fun ξ => X.horizontal x (Real.exp ξ) C by funext ξ γ; rw [pow_one, Colours.horizontal]] at ex
  obtain ⟨Φ, ey, ec⟩ := ex
  obtain ⟨Y, -, so, -⟩ := exists_solves (C := U.mark) U.curve U.nonneg (by linarith [U.sum_le]) (fun _ => hC.cap ..) le_rfl
    le_rfl δ0 hm fun _ => hC.height ..
  exact ⟨Φ, Y, U.sections hC si so δ0 Φ ey ec (by linarith) ε1 (by positivity) (inv_pow ..).ge (by linarith) (big.cost hE)
    le_rfl (by simp)⟩

end ShtukaTheory.Positive.Cover.Sheaves
