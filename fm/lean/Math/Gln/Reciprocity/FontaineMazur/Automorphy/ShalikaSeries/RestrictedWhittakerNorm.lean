import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Basic
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Volume

open MeasureTheory Set Filter
open scoped ENNReal

namespace FontaineMazurTheory.Automorphy

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

theorem exists_le_lintegral_seed : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, ∀ m > 0, ∀ w : G K n → ℂ, IsSeed N m w →
    1 ≤ N ^ c * ∫⁻ g, ‖w g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) := by
  obtain ⟨c, hc⟩ := exists_le_quotientMeasure K n
  refine ⟨3 * c + 2 * 2, ?_⟩
  filter_upwards [(tendsto_pow_atTop three_ne_zero).eventually hc, eventually_ge_atTop 2] with N h two m hm w hw
  have two' : (2 : ℝ) ≤ N := mod_cast two
  refine (h (unipotent n K) {g | 1 ≤ (N : ℝ) ^ 2 * ‖w g‖} fun γ hγ u hu => ?_).trans ?_
  · have h1 := hw.osc.norm_sub_le hm (near_anti (dvd_pow_self N three_ne_zero) (by positivity) hu) 1
    have h2 := hu.2
    rw [one_mul, norm_sub_rev] at h1
    push_cast at h2
    rw [mem_setOf_eq, hw.whittaker.fixedBy γ hγ]
    nlinarith [mul_le_mul_of_nonneg_left ((norm_sub_norm_le _ _).trans h1) (sq_nonneg (N : ℝ)), hw.large]
  rw [pow_add, pow_mul, pow_mul, mul_assoc, Nat.cast_pow, ← lintegral_const_mul' _ _ (by simp)]
  gcongr
  have meas := (hw.osc.continuous hm (by omega)).measurable.enorm
  refine meas_le_lintegral₀ ((meas.pow_const 2).const_mul _).aemeasurable fun g hg => ?_
  rw [← mul_pow]
  refine one_le_pow₀ ?_
  have le := ENNReal.one_le_ofReal.2 hg
  rwa [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm, ENNReal.ofReal_pow N.cast_nonneg, ENNReal.ofReal_natCast] at le

theorem exists_lintegral_seed_le : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, ∀ m, ∀ w : G K n → ℂ, IsSeed N m w →
    ∫⁻ g, ‖w g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) ≤ N ^ c := by
  refine (exists_quotientMeasure_ball_le K n).imp fun c hc => hc.mono fun N h m w hw =>
    le_trans (lintegral_le_meas (fun g => pow_le_one' ?_ 2) fun g out => ?_) h
  · rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hw.osc.norm_le g
  · simp [not_imp_comm.1 (hw.support g) out]

end FontaineMazurTheory.Automorphy
