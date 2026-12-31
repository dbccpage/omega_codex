import Mathlib

noncomputable section
namespace Automorphic.Rankin
open MeasureTheory Finset
open scoped SchwartzMap ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {r δ : ℝ} {h : 𝓢(E, ℂ)} {z : E → ℂ}

def Within (h : E → ℂ) (r : ℝ) : Prop := ∀ u, h u ≠ 0 → ‖u‖ ≤ r

omit [MeasurableSpace E] [BorelSpace E] in
theorem Within.compact {h : E → ℂ} (w : Within h r) : HasCompactSupport h :=
  .of_support_subset_isCompact (isCompact_closedBall 0 r) fun u n => mem_closedBall_zero_iff.2 (w u n)

theorem Within.integrable (w : Within h r) (c : Continuous z) : Integrable (fun u => h u * z u) μ :=
  (h.continuous.mul c).integrable_of_hasCompactSupport w.compact.mul_right

theorem Within.continuous (w : Within h r) {z : E → E → ℂ} (c : Continuous z.uncurry) : Continuous fun x => ∫ u, h u * z x u ∂μ :=
  (continuous_parametric_integral_of_continuous (f := fun x u => h u * z x u) (by fun_prop) w.compact).congr fun x =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u n => by rw [image_eq_zero_of_notMem_tsupport n, zero_mul]

theorem Within.differentiable (w : Within h r) {g : E → ℂ} (c : Continuous z) (d : Continuous g) :
    Differentiable ℂ fun s => ∫ u, h u * (z u * Complex.exp (s * g u)) ∂μ := fun s =>
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s u => h u * (z u * (Complex.exp (s * g u) * g u)))
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one ‖s‖))) (.of_forall fun _ => by fun_prop) (w.integrable μ (by fun_prop)) (by fun_prop)
    (.of_forall fun u t m => by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]; grw [Complex.norm_exp_le_exp_norm, norm_mul, mem_ball_zero_iff.1 m])
    (w.integrable μ (z := fun u => z u * (Real.exp ((‖s‖ + 1) * ‖g u‖) * g u)) (by fun_prop)).norm
    (.of_forall fun u t _ => (((hasDerivAt_mul_const (g u)).cexp).const_mul _).const_mul _)).2.differentiableAt

theorem exists_average (p : 0 < r) : ∃ h : 𝓢(E, ℂ), Within h r ∧ ∀ {z : E → ℂ} {c δ}, Continuous z → (∀ u, ‖u‖ ≤ r → ‖z u - c‖ ≤ δ) →
    ‖∫ u, h u * z u ∂μ - c‖ ≤ δ := by
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos p, half_lt_self p⟩
  let h : 𝓢(E, ℂ) := ((b.hasCompactSupport_normed (μ := μ)).comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff_normed)
  have e (u) : h u = b.normed μ u := rfl
  have w : Within h r := fun u n => (mem_ball_zero_iff.1 (b.support_normed_eq (μ := μ) ▸ Complex.ofReal_ne_zero.1 n)).le
  refine ⟨h, w, fun {z c δ} k l => ?_⟩
  have : c = ∫ u, h u * c ∂μ := by simp [e, integral_mul_const, integral_complex_ofReal, b.integral_normed]
  rw [this, ← integral_sub (w.integrable μ k) (w.integrable μ continuous_const)]
  refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const δ) (.of_forall fun u => ?_)).trans (by simp [integral_mul_const, b.integral_normed])
  rw [← mul_sub, norm_mul, ← Complex.norm_of_nonneg (b.nonneg_normed u), ← e]
  by_cases n : h u = 0
  · simp [n]
  · grw [l u (w u n)]

theorem exists_kernel (p : 0 < r) (N : ℕ) : ∃ h : 𝓢(E, ℂ), Within h (N * r) ∧ ∀ {z : E → ℂ} {δ}, Continuous z →
    (∀ u, ‖u‖ ≤ r → ‖(fwdDiff u)^[N] z 0‖ ≤ δ) → ‖∫ u, h u * z u ∂μ - z 0‖ ≤ δ := by
  obtain ⟨h, w, m⟩ := exists_average μ p
  have (j : ℕ) : ∃ k : 𝓢(E, ℂ), Within k ((j + 1) * r) ∧ ∀ z : E → ℂ, ∫ u, k u * z u ∂μ = ∫ u, h u * z ((j + 1) • u) ∂μ := by
    have q : (0 : ℝ) < j + 1 := by positivity
    let k (u) := (((j : ℝ) + 1) ^ Module.finrank ℝ E)⁻¹ • h (((j : ℝ) + 1)⁻¹ • u)
    have v : Within k ((j + 1) * r) := fun u n => by
      simpa [norm_smul, abs_of_pos q, inv_mul_le_iff₀ q] using w _ (right_ne_zero_of_smul n)
    have s : ContDiff ℝ ∞ k := have := h.smooth ⊤; by fun_prop
    refine ⟨v.compact.toSchwartzMap s, v, fun z => ?_⟩
    have := μ.integral_comp_smul_of_nonneg (fun u => h (((j : ℝ) + 1)⁻¹ • u) * z u) (j + 1) (hR := q.le)
    simp only [inv_smul_smul₀ q.ne', ← integral_smul, ← smul_mul_assoc] at this
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, this]; rfl
  choose k v e using this
  let c (j) : ℂ := (-1) ^ (N - j) * N.choose j
  have o : ‖c 0‖ = 1 := by simp [c]
  refine ⟨∑ j ∈ range N, (-c (j + 1) / c 0) • k j, fun u n => ?_, fun {z δ} d l => ?_⟩
  · rw [_root_.sum_apply] at n
    obtain ⟨j, a, b⟩ := exists_ne_zero_of_sum_ne_zero n
    exact (v j u (right_ne_zero_of_mul b)).trans (by gcongr; exact_mod_cast mem_range.1 a)
  have s (u) : (fwdDiff u)^[N] z 0 = ∑ j ∈ range N, c (j + 1) * z ((j + 1) • u) - -(c 0 * z 0) := by
    simp [fwdDiff_iter_eq_sum_shift, sum_range_succ', c]
  simp only [s] at l
  refine le_trans (le_of_eq ?_) (m (by fun_prop) l)
  rw [← one_mul ‖_‖, ← o, ← norm_neg (c 0), ← norm_mul]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc, mul_left_comm (h _)]
  rw [integral_finsetSum _ fun j _ => ((v j).integrable μ d).const_mul _, integral_finsetSum _ fun j _ => (w.integrable μ (by fun_prop)).const_mul _,
    mul_sub, mul_sum, neg_mul]
  congr 3 with j
  have : c 0 ≠ 0 := by simp [c]
  rw [integral_const_mul, integral_const_mul, e]; field_simp

end Automorphic.Rankin
