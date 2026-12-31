import Mathlib

namespace AutomorphicGLn.Converse
open Polynomial Set

variable {φ : ℂ[X]} {a b x y M Y δ : ℝ}

theorem exists_re_poly (φ : ℂ[X]) : ∃ P : ℝ[X], P.natDegree ≤ φ.natDegree ∧ ∀ t : ℝ, P.eval t = (φ.eval (t : ℂ)).re := by
  refine ⟨∑ i ∈ Finset.range (φ.natDegree + 1), C (φ.coeff i).re * X ^ i,
    natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range_succ_iff.1 hi),
    fun t => ?_⟩
  simp [eval_eq_sum_range (p := φ), eval_finsetSum, ← Complex.ofReal_pow]

theorem markov_one (hY : φ.natDegree ≤ Y) (h : ∀ t ∈ Icc (-1 : ℝ) 1, ‖φ.eval (t : ℂ)‖ ≤ 1) :
    (φ.derivative.eval 1).re ≤ Y ^ 2 := by
  obtain ⟨P, hP, e⟩ := exists_re_poly φ
  have d : P.derivative.eval 1 = (φ.derivative.eval 1).re :=
    (P.hasDerivAt 1).unique (by simpa only [e, Complex.ofReal_one] using (φ.hasDerivAt ((1 : ℝ) : ℂ)).real_of_complex)
  have := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) le_rfl (degree_le_of_natDegree_le hP)
    fun t ht => e t ▸ (Complex.abs_re_le_norm _).trans (h t ht)
  simp only [Function.iterate_one, d, Chebyshev.derivative_T_eval_one, Int.cast_natCast] at this
  exact this.trans (by gcongr)

theorem markov_end (hY : φ.natDegree ≤ Y) (h : ∀ t ∈ uIcc y x, ‖φ.eval (t : ℂ)‖ ≤ M) :
    |x - y| * ‖φ.derivative.eval (x : ℂ)‖ ≤ 2 * Y ^ 2 * M := by
  have M0 := (norm_nonneg _).trans (h y left_mem_uIcc)
  suffices ∀ M' > M, |x - y| * ‖φ.derivative.eval (x : ℂ)‖ ≤ 2 * Y ^ 2 * M' from
    ge_of_tendsto (((continuous_const_mul _).tendsto M).mono_left (nhdsWithin_le_nhds (s := Ioi M)))
      (eventually_nhdsWithin_of_forall this)
  intro M' hM
  have M1 : 0 < M' := M0.trans_lt hM
  obtain ⟨c, hc, e⟩ := Complex.exists_norm_eq_mul_self (((x - y : ℝ) : ℂ) * φ.derivative.eval (x : ℂ))
  have := markov_one (Y := Y) (φ := C (c / M') * φ.comp (C ((x - y : ℂ) / 2) * X + C ((x + y : ℂ) / 2))) ?_ ?_
  · rw [show eval 1 (derivative _) = ((|x - y| * ‖φ.derivative.eval (x : ℂ)‖ / (2 * M') : ℝ) : ℂ) from ?_,
      Complex.ofReal_re, div_le_iff₀ (by positivity)] at this
    · linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at e
    rw [Complex.ofReal_div, e]
    simp [derivative_comp, show (x - y : ℂ) / 2 + (x + y) / 2 = x by ring]; ring
  · refine le_trans (Nat.cast_le.2 ((natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_))) hY
    exact (Nat.mul_le_mul_left _ natDegree_linear_le).trans (by simp)
  · intro t ht
    have := h ((x - y) / 2 * t + (x + y) / 2) (segment_subset_uIcc _ _
      ⟨(1 - t) / 2, (1 + t) / 2, by linarith [ht.2], by linarith [ht.1], by ring, by simp only [smul_eq_mul]; ring⟩)
    push_cast at this
    simpa [hc, abs_of_pos M1, inv_mul_le_one₀ M1] using this.trans hM.le

theorem markov (hab : a < b) (hY : φ.natDegree ≤ Y) (h : ∀ t ∈ Icc a b, ‖φ.eval (t : ℂ)‖ ≤ M) :
    ∀ x ∈ Icc a b, ‖φ.derivative.eval (x : ℂ)‖ ≤ 4 * Y ^ 2 / (b - a) * M := by
  intro x hx
  have l := markov_end hY fun t ht => h t (uIcc_subset_Icc (left_mem_Icc.2 hab.le) hx ht)
  have r := markov_end hY fun t ht => h t (uIcc_subset_Icc (right_mem_Icc.2 hab.le) hx ht)
  rw [abs_of_nonneg (sub_nonneg.2 hx.1)] at l
  rw [abs_of_nonpos (sub_nonpos.2 hx.2)] at r
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hab)]
  linarith

theorem markov_net (hab : a < b) (hY : φ.natDegree ≤ Y) (hδ : 8 * Y ^ 2 * δ ≤ b - a)
    (h : ∀ x ∈ Icc a b, ∃ y ∈ Icc a b, |x - y| ≤ δ ∧ ‖φ.eval (y : ℂ)‖ ≤ M) : ∀ x ∈ Icc a b, ‖φ.eval (x : ℂ)‖ ≤ 2 * M := by
  obtain ⟨z, hz, top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le)
    (f := fun t : ℝ => ‖φ.eval (t : ℂ)‖) (by fun_prop)
  obtain ⟨y, hy, near, le⟩ := h z hz
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (t : ℝ) _ => (φ.hasDerivAt (t : ℂ)).comp_ofReal.hasDerivWithinAt) (markov hab hY fun t ht => top ht) hy hz
  have w := sub_pos.2 hab
  have half : 4 * Y ^ 2 / (b - a) * ‖z - y‖ ≤ 1 / 2 := by
    grw [Real.norm_eq_abs, near, div_mul_eq_mul_div, div_le_iff₀ w]; linarith
  grw [mul_right_comm, half, ← norm_sub_norm_le] at this
  exact fun x hx => le_trans (top hx) (by linarith)

theorem markov_integral (hab : a < b) (hY : φ.natDegree ≤ Y) (one : 1 ≤ Y) :
    ∀ x ∈ Icc a b, ‖φ.eval (x : ℂ)‖ ≤ 16 * Y ^ 2 / (b - a) * ∫ t in a..b, ‖φ.eval (t : ℂ)‖ := by
  have w := sub_pos.2 hab
  have c : Continuous fun t : ℝ => ‖φ.eval (t : ℂ)‖ := by fun_prop
  set δ := (b - a) / (8 * Y ^ 2) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ b - a := div_le_self w.le (by nlinarith)
  intro x hx
  refine (markov_net (δ := δ) (M := (∫ t in a..b, ‖φ.eval (t : ℂ)‖) / δ) hab hY (mul_div_cancel₀ _ (by positivity)).le
    (fun x hx => ?_) x hx).trans_eq (by rw [hδ]; field_simp; ring)
  obtain ⟨u, u1, u2, u3, u4⟩ : ∃ u, a ≤ u ∧ u + δ ≤ b ∧ u ≤ x ∧ x ≤ u + δ := ⟨min x (b - δ), by grind⟩
  have le : u ≤ u + δ := by linarith
  obtain ⟨y, hy, bot⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 le) c.continuousOn
  refine ⟨y, Icc_subset_Icc u1 u2 hy, abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩, (le_div_iff₀' δ0).2 ?_⟩
  refine le_trans ?_ (intervalIntegral.integral_mono_interval u1 le u2 (.of_forall fun _ => norm_nonneg _) (c.intervalIntegrable _ _))
  simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) le intervalIntegrable_const
    (c.intervalIntegrable _ _) fun t ht => bot ht

end AutomorphicGLn.Converse
