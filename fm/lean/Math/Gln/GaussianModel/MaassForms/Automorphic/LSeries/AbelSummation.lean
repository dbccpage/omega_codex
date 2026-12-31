import Mathlib

namespace Maass.Automorphic.Series
open Filter Topology MeasureTheory Set Real
variable {q : ℕ → ℝ} {s β : ℝ}

theorem integral_weight (h : 1 < s) (b : 0 < β) :
    IntegrableOn (fun y : ℝ => y ^ (s - 2)) (Ioc 0 β) ∧ ∫ y in Ioc 0 β, y ^ (s - 2) = β ^ (s - 2) * β / (s - 1) := by
  refine ⟨(intervalIntegral.intervalIntegrable_rpow' (by linarith)).1, ?_⟩
  rw [← intervalIntegral.integral_of_le b.le, integral_rpow (.inl (by linarith)), zero_rpow (by linarith), rpow_add_one b.ne']; ring

theorem series_le (h : ∀ n, 0 ≤ q n) {ψ : ℝ → ℝ} (p : ∀ y, 0 ≤ ψ y) {Y C : ℝ} (l : 0 < Y) (c : ContinuousAt ψ Y) (z : 0 < ψ Y)
    (k : ∀ y > 0, ∀ t : Finset ℕ, ∑ n ∈ t, q n / n * ψ (n * y) ≤ C) :
    ∃ K, ∀ s ∈ Ioc (1 : ℝ) 2, ∀ t : Finset ℕ, ∑ n ∈ t, q n * n ^ (-s) ≤ K / (s - 1) := by
  obtain ⟨δ, d, e⟩ := exists_between z
  obtain ⟨β, b, w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (nhdsWithin_le_nhds (c.eventually_const_le e))
  have b' := sub_pos.2 (mem_Ioi.1 b)
  replace b : 0 < β := l.trans b
  refine ⟨C * β / (δ * (β - Y)), fun s i t => ?_⟩
  obtain ⟨I, J⟩ := integral_weight i.1 b
  let U (n : ℕ) := (Ioc (Y / n) (β / n)).indicator fun _ => (β / n) ^ (s - 2) * (q n / n * δ)
  have u n (_ : n ∈ t) : Integrable (U n) (volume.restrict (Ioc 0 β)) := (integrable_const _).indicator measurableSet_Ioc
  have v n : ∫ y in Ioc 0 β, U n y = q n * n ^ (-s) * (β ^ (s - 2) * δ * (β - Y)) := by
    obtain rfl | m := n.eq_zero_or_pos
    · simp [U, zero_rpow (show -s ≠ 0 by linarith [i.1])]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 (Ioc_subset_Ioc (by positivity) (div_le_self b.le (mod_cast m))),
      setIntegral_const, volume_real_Ioc_of_le (by gcongr; linarith), div_rpow b.le n.cast_nonneg, rpow_sub (x := n) (by positivity),
      rpow_neg n.cast_nonneg, rpow_two, smul_eq_mul]
    field_simp
  have m := setIntegral_mono_on (integrable_finsetSum t u) (I.mul_const C) measurableSet_Ioc fun y ⟨j, _⟩ => by
    grw [← k y j t, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have := h n; have := p (n * y)
    refine indicator_apply_le' (fun m => ?_) fun _ => by positivity
    obtain rfl | o := n.eq_zero_or_pos
    · simp
    gcongr ?_ * (_ * ?_)
    exacts [rpow_le_rpow_of_nonpos j m.2 (sub_nonpos.2 i.2), w ⟨(div_lt_iff₀' (by positivity)).1 m.1, (le_div_iff₀' (by positivity)).1 m.2⟩]
  rw [integral_finsetSum t u, funext v, ← Finset.sum_mul, integral_mul_const, J, ← le_div_iff₀ (by positivity)] at m
  exact m.trans_eq (by field_simp)

theorem le_series (h : ∀ n, 0 ≤ q n) {c : ℝ} (p : 0 < c) (k : ∀ᶠ y in 𝓝[>] 0, c ≤ ∑' n, q n / n * (n * y / (1 + (n * y) ^ 2)) ^ 2) :
    ∃ K > 0, ∀ s ∈ Ioc (1 : ℝ) 2, Summable (fun n => q n * n ^ (-s)) → K / (s - 1) ≤ ∑' n, q n * n ^ (-s) := by
  obtain ⟨β, b, w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (k.and (nhdsWithin_le_nhds (ge_mem_nhds one_pos)))
  rw [mem_Ioi] at b
  refine ⟨β * c / π, by positivity, fun s i S => ?_⟩
  obtain ⟨I, J⟩ := integral_weight i.1 b
  let U (n : ℕ) (y : ℝ) := q n * n ^ (-s) * n * (1 + (n * y) ^ 2)⁻¹
  have u n : ∫⁻ y, .ofReal (U n y) ≤ .ofReal (q n * n ^ (-s) * π) := by
    obtain rfl | m := n.eq_zero_or_pos
    · simp [U]
    have := h n
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _) (.of_forall fun y => by positivity),
      integral_const_mul, Measure.integral_comp_mul_left fun y => (1 + y ^ 2)⁻¹]
    simp [mul_assoc, m.ne']
  have v y (j : y ∈ Ioc 0 β) : ENNReal.ofReal (y ^ (s - 2) * c) ≤ ∑' n, .ofReal (U n y) := by
    have o := j.1
    have T : Summable fun n => q n / n * (n * y / (1 + (n * y) ^ 2)) ^ 2 := by_contra fun n => p.not_ge (tsum_eq_zero_of_not_summable n ▸ (w j).1)
    grw [(w j).1, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun n => by have := h n; positivity) (T.mul_left _)]
    refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
    obtain rfl | m := n.eq_zero_or_pos
    · simp [U]
    have := h n
    have e : (n * y) ^ s ≤ 1 + (n * y) ^ 2 := by
      obtain l | l := le_total (n * y) 1
      · exact le_add_of_le_of_nonneg (rpow_le_one (by positivity) l (by linarith [i.1])) (by positivity)
      · exact le_add_of_nonneg_of_le zero_le_one (rpow_two _ ▸ rpow_le_rpow_of_exponent_le l i.2)
    refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 e))
    simp only [U, rpow_sub o, rpow_two, mul_rpow n.cast_nonneg o.le, rpow_neg n.cast_nonneg]
    field_simp
  have m := (setLIntegral_mono' (μ := volume) measurableSet_Ioc v).trans (setLIntegral_le_lintegral ..)
  have n n : 0 ≤ q n * n ^ (-s) * π := by have := h n; positivity
  have := sub_pos.2 i.1
  rw [← ofReal_integral_eq_lintegral_ofReal (I.mul_const c) (ae_restrict_of_forall_mem measurableSet_Ioc fun y ⟨_, _⟩ => by positivity),
    lintegral_tsum fun n => by fun_prop] at m
  replace m := m.trans (ENNReal.tsum_le_tsum u)
  rw [← ENNReal.ofReal_tsum_of_nonneg n (S.mul_right _), ENNReal.ofReal_le_ofReal_iff (tsum_nonneg n), integral_mul_const, J, tsum_mul_right,
    ← div_le_iff₀ pi_pos] at m
  grw [← m, ← one_le_rpow_of_pos_of_le_one_of_nonpos b (w ⟨b, le_rfl⟩).2 (sub_nonpos.2 i.2)]
  exact le_of_eq (by ring)

end Maass.Automorphic.Series
