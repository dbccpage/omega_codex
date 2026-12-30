import Gln.Reciprocity.FontaineMazur.Heights.Divisor
import Gln.Reciprocity.FontaineMazur.Heights.LogFrequency
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.TentFunction

noncomputable section
namespace FontaineMazurTheory.Heights

variable {r μ : ℝ}

theorem continuous_tent : Continuous tent := Weil.continuous_truncatedTriangleWave
theorem continuous_gap : Continuous fun p : ℝ × ℝ => gap p.1 p.2 := by
  have e (p : ℝ × ℝ) : gap p.1 p.2 = max p.2 0 * Weil.truncatedTriangleWave (p.1 / p.2) := by
    unfold gap
    split_ifs with h
    · rw [max_eq_left h.le]; rfl
    · rw [max_eq_right (not_lt.1 h), zero_mul]
  simp only [e]
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases zero : p.2 = 0
  · rw [ContinuousAt, zero, max_self, zero_mul]
    exact squeeze_zero (fun _ => mul_nonneg (le_max_right ..) (Weil.truncatedTriangleWave_nonneg _))
      (fun _ => mul_le_of_le_one_right (le_max_right ..) (Weil.truncatedTriangleWave_le_one _))
      (Continuous.tendsto' (by fun_prop) _ _ (by simp [zero]))
  · fun_prop (disch := exact zero)
theorem gap_nonneg (r μ : ℝ) : 0 ≤ gap r μ := by
  unfold gap; split_ifs with h; exacts [mul_nonneg h.le (Weil.truncatedTriangleWave_nonneg _), le_rfl]
theorem gap_le_of_nonneg (r : ℝ) (pos : 0 ≤ μ) : gap r μ ≤ μ := by
  unfold gap; split_ifs; exacts [mul_le_of_le_one_right pos (Weil.truncatedTriangleWave_le_one _), pos]
theorem gap_le (pos : 0 < r) (μ : ℝ) : gap r μ ≤ r := by
  unfold gap
  split_ifs with h
  exacts [(le_div_iff₀' h).1 ((Weil.truncatedTriangleWave_le_abs _).trans (abs_of_pos (div_pos pos h)).le), pos.le]
theorem gap_support (pos : 0 < r) (ne : gap r μ ≠ 0) : μ ∈ Set.Ioc 0 (2 * r) := by
  obtain ⟨h, ne⟩ := ite_ne_right_iff.1 ne
  refine ⟨h, not_lt.1 fun lt => right_ne_zero_of_mul ne (Weil.wave_eq_zero_of_abs_le ?_)⟩
  rw [abs_of_pos (div_pos pos h), div_le_iff₀ h]
  linarith
theorem gap_eq_ofLog (pos : 0 < r) : gap r = ofLog (r • translate (Real.log r) Weil.tent) :=
  funext fun μ => ite_congr rfl (fun h => by
    show μ * Weil.truncatedTriangleWave _ = r * Weil.tent (_ - _)
    rw [Weil.tent, neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_log pos, Real.exp_log h]
    field_simp) fun _ => rfl

theorem deg_gap (pos : 0 < r) : deg (gap r) = r * Real.log 2 := by simp [gap_eq_ofLog pos]
theorem wt_gap (pos : 0 < r) : wt (gap r) = r ^ 2 * Real.log 2 := by
  simp [gap_eq_ofLog pos, Real.exp_log pos, sq, mul_assoc]
theorem IsNull.isDivisor {ν : ℝ → ℝ} (h : IsNull ν) : ∃ C, IsDivisor C ν := by
  obtain ⟨σ, lo, hi, low, cont, nonneg, support, eq⟩ := h
  obtain rfl := funext eq
  have int : MeasureTheory.Integrable σ := cont.integrable_of_hasCompactSupport
    (.intro isCompact_Icc fun r h => not_not.1 (mt (support r) h))
  have joint : Continuous fun p : ℝ × ℝ => σ p.1 * gap p.1 p.2 := cont.fst'.mul continuous_gap
  refine exists_isDivisor_of_le (A := ∫ r, σ r) (B := 2 * hi) joint.stronglyMeasurable.integral_prod_left'.measurable
    (fun μ => MeasureTheory.integral_nonneg fun r => mul_nonneg (nonneg r) (gap_nonneg r μ)) (fun μ pos => ?_)
    fun μ ne => ?_
  · rw [← MeasureTheory.integral_mul_const]
    exact MeasureTheory.integral_mono_of_nonneg (.of_forall fun r => mul_nonneg (nonneg r) (gap_nonneg r μ))
      (int.mul_const μ) (.of_forall fun r => mul_le_mul_of_nonneg_left (gap_le_of_nonneg r pos.le) (nonneg r))
  · obtain ⟨r, ne⟩ := MeasureTheory.exists_ne_zero_of_integral_ne_zero ne
    have mem := support r (left_ne_zero_of_mul ne)
    exact Set.Ioc_subset_Ioc_right (by linarith [mem.2]) (gap_support (low.trans_le mem.1) (right_ne_zero_of_mul ne))

end FontaineMazurTheory.Heights
