import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Defs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric

namespace FontaineMazurTheory.Automorphy.Completion

variable {ι : Type} {ρ : ι → ℂ} {B : ℝ → ℂ} {c : ℝ} {m : ℕ} {z : ℂ}

theorem exists_eq_const_mul {F G l : ℂ → ℂ} {σ : ℝ} (hF : ∀ s, σ < s.re → HasDerivAt F (F s * l s) s)
    (hG : ∀ s, σ < s.re → G s ≠ 0 ∧ HasDerivAt G (G s * l s) s) : ∃ a, ∀ s, σ < s.re → F s = a * G s := by
  have h (s) (hs) : HasDerivAt (F / G) 0 s := ((hF s hs).div (hG s hs).2 (hG s hs).1).congr_deriv (by ring)
  obtain ⟨a, ha⟩ := (isOpen_lt continuous_const continuous_re).exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_re_gt σ).isPreconnected (fun s hs => (h s hs).differentiableAt.differentiableWithinAt) fun s hs => (h s hs).deriv
  exact ⟨a, fun s hs => (div_eq_iff (hG s hs).1).1 (ha s hs)⟩

private def factor (z s : ℂ) : ℂ := (1 + (s - 2) * (2 - z)⁻¹) * exp (-((s - 2) * (2 - z)⁻¹))

private theorem two_sub_ne (hz : z.re = 1 / 2) : 2 - z ≠ 0 := ne_zero_of_re_pos (by norm_num [hz])

private theorem factor_eq (hz : z.re = 1 / 2) (s : ℂ) : factor z s = (s - z) * (2 - z)⁻¹ * exp (-((s - 2) * (2 - z)⁻¹)) := by
  have := two_sub_ne hz
  rw [factor]; congr 1; field_simp; ring

private theorem re_inv_two_sub (hz : z.re = 1 / 2) : (2 - z)⁻¹.re = 3 / 2 * ‖(2 - z)⁻¹‖ ^ 2 := by
  rw [inv_re, Complex.sq_norm, map_inv₀, sub_re, hz, re_ofNat]; ring

private theorem exists_product (re : ∀ i, (ρ i).re = 1 / 2) (sum : Summable fun i => ‖(2 - ρ i)⁻¹‖ ^ 2) :
    ∃ ξ, Differentiable ℂ ξ ∧ (∀ s, HasProd (fun i => factor (ρ i) s) (ξ s)) ∧
      ∀ s, (∀ i, s ≠ ρ i) → ξ s ≠ 0 ∧ HasSum (fun i => (s - ρ i)⁻¹ - (2 - ρ i)⁻¹) (logDeriv ξ s) := by
  have small (R : ℝ) : ∀ᶠ i in cofinite, R * ‖(2 - ρ i)⁻¹‖ ≤ 1 := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using (sum.tendsto_cofinite_zero.sqrt.const_mul R).eventually_le_const (u := 1) (by simp)
  have bound (R : ℝ) : ∀ᶠ i in cofinite, ∀ s ∈ ball 2 R, ‖factor (ρ i) s - 1‖ ≤ 3 * R ^ 2 * ‖(2 - ρ i)⁻¹‖ ^ 2 := by
    filter_upwards [small R] with i hi s hs
    have le : ‖(s - 2) * (2 - ρ i)⁻¹‖ ≤ R * ‖(2 - ρ i)⁻¹‖ := norm_mul_le_of_le (mem_ball_iff_norm.1 hs).le le_rfl
    unfold factor
    generalize (s - 2) * (2 - ρ i)⁻¹ = x at le
    have two : ‖1 + x‖ ≤ 2 := by grw [norm_add_le, le, hi]; norm_num
    rw [show (1 + x) * exp (-x) - 1 = (1 + x) * (exp (-x) - 1 - -x) - x ^ 2 by ring]
    grw [norm_sub_le, norm_mul, two, norm_exp_sub_one_sub_id_le (by simpa using le.trans hi), norm_neg, norm_pow, le]
    linarith
  have diff (i) : Differentiable ℂ (factor (ρ i)) := by unfold factor; fun_prop
  have prod (R : ℝ) : HasProdLocallyUniformlyOn (fun i => factor (ρ i)) (fun s => ∏' i, factor (ρ i) s) (ball 2 R) := by
    simpa only [add_sub_cancel] using (sum.mul_left _).hasProdLocallyUniformlyOn_one_add isOpen_ball (bound R)
      fun i => ((diff i).sub_const 1).continuous.continuousOn
  have mem (s : ℂ) : s ∈ ball 2 (dist s 2 + 1) := by simp
  refine ⟨fun s => ∏' i, factor (ρ i) s, fun s => (TendstoLocallyUniformlyOn.differentiableOn (prod _)
    (.of_forall fun t => by fun_prop) isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem s)),
    fun s => (prod _).hasProd (mem s), fun s hs => ?_⟩
  have n₁ (i) := sub_ne_zero.2 (hs i)
  have n₂ (i) := two_sub_ne (re i)
  have ne (i) : factor (ρ i) s ≠ 0 := by simp [factor_eq (re i), n₁, n₂]
  have ne' : ∏' i, factor (ρ i) s ≠ 0 := by
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable (f := fun i => factor (ρ i) s - 1) (by simpa using ne)
      ((sum.mul_left _).of_norm_bounded_eventually ((bound _).mono fun i h => h s (mem s))).norm
  have log (i) : logDeriv (factor (ρ i)) s = (s - ρ i)⁻¹ - (2 - ρ i)⁻¹ := by
    have d := ((hasDerivAt_id' s).sub_const 2).mul_const (2 - ρ i)⁻¹
    have d' : HasDerivAt (factor (ρ i)) _ s := (d.const_add 1).fun_mul d.fun_neg.cexp
    have := n₁ i; have := n₂ i
    rw [logDeriv_apply, d'.deriv, factor_eq (re i)]; field_simp; ring
  have summable : Summable fun i => (s - ρ i)⁻¹ - (2 - ρ i)⁻¹ := by
    refine (sum.mul_left (2 * ‖2 - s‖)).of_norm_bounded_eventually ((small (2 * ‖2 - s‖)).mono fun i hi => ?_)
    have eq : ‖(s - ρ i)⁻¹ - (2 - ρ i)⁻¹‖ = ‖(s - ρ i)⁻¹‖ * ‖2 - s‖ * ‖(2 - ρ i)⁻¹‖ := by
      rw [inv_sub_inv' (n₁ i) (n₂ i), sub_sub_sub_cancel_right, norm_mul, norm_mul]
    have le : ‖(s - ρ i)⁻¹‖ ≤ 2 * ‖(2 - ρ i)⁻¹‖ := by
      linarith [norm_sub_norm_le (s - ρ i)⁻¹ (2 - ρ i)⁻¹, mul_le_mul_of_nonneg_left hi (norm_nonneg (s - ρ i)⁻¹)]
    grw [eq, le]; linarith
  rw [logDeriv_tprod_eq_tsum (f := fun i => factor (ρ i)) isOpen_ball (mem s) ne (fun i => (diff i).differentiableOn)
    (by simpa only [log]) ⟨_, prod _⟩ ne']
  exact ⟨ne', by simpa only [log] using summable.hasSum⟩

theorem meromorphic_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic (logDeriv f) :=
  fun s => (hf.analyticAt s).deriv.meromorphicAt.div (hf.analyticAt s).meromorphicAt

namespace IsCompletion

theorem nonneg (h : IsCompletion B c 0) : 0 ≤ c := by
  obtain ⟨ι, ρ, -, sum, -⟩ := h.zeros
  have := sum.nonneg fun _ => sq_nonneg _
  push_cast at this; linarith

theorem hasPhase (h : IsCompletion B c m) : HasPhase B fun _ => -c / 2 := by
  obtain ⟨ι, ρ, re, sum, eq⟩ := h.zeros
  obtain ⟨ξ, diff, -, log⟩ := exists_product re sum.summable
  have : Countable ι := countable_univ_iff.1 (sum.summable.countable_support.mono fun i _ => by simp [two_sub_ne (re i)])
  refine ⟨h.converges one_lt_two le_rfl, fun s => logDeriv ξ s - m * (s⁻¹ + (s - 1)⁻¹ - 3 / 2),
    fun s => (meromorphic_logDeriv diff s).sub (by fun_prop), ?_, ?_⟩
  · filter_upwards [tendsto_comap.eventually_gt_atTop 1] with s hs
    rw [(log s fun i e => by norm_num [e, re] at hs).2.unique (eq s hs), add_sub_cancel_left]
  filter_upwards [ae_all_iff.2 fun i => volume.ae_ne (ρ i).im] with t ht
  have h1 := (hasSum_re (log (1 / 2 + t * I) fun i e => ht i (by simp [← e])).2).unique
    ((sum.mul_left (3 / 2)).neg.congr_fun fun i => by rw [sub_re, re_inv_two_sub (re i), inv_re]; simp [re])
  have h2 : ((1 / 2 + t * I)⁻¹ + (1 / 2 + t * I - 1)⁻¹).re = 0 := by norm_num [normSq_apply]; ring
  rw [sub_re, h1, ← ofReal_natCast, re_ofReal_mul, sub_re, h2]
  norm_num; ring

theorem exists_entire (h : IsCompletion B c 0) {F : ℂ → ℂ} {κ : ℂ} (hF : ∀ s, 1 < s.re → HasDerivAt F (F s * (laplace B s + κ)) s) :
    ∃ Z, Differentiable ℂ Z ∧ (∀ s, 1 < s.re → Z s = F s) ∧
      ∀ (s : ℂ) (d : ℝ), |s.re - 1 / 2| ≤ |s.re + d - 1 / 2| → ‖Z s‖ ≤ Real.exp (d * (c / 2 - κ.re)) * ‖Z (s + d)‖ := by
  obtain ⟨ι, ρ, re, sum, eq⟩ := h.zeros
  obtain ⟨ξ, diff, prod, log⟩ := exists_product re sum.summable
  obtain ⟨a, ha⟩ := exists_eq_const_mul (G := fun s => ξ s * exp (s * κ)) hF fun s hs => by
    obtain ⟨ne, h1⟩ := log s fun i e => by norm_num [e, re] at hs
    refine ⟨by simpa, ((diff s).hasDerivAt.fun_mul (hasDerivAt_mul_const κ).cexp).congr_deriv ?_⟩
    rw [(div_eq_iff ne).1 (h1.unique (eq s hs))]; ring
  refine ⟨fun s => a * (ξ s * exp (s * κ)), by fun_prop, fun s hs => (ha s hs).symm, fun s d far => ?_⟩
  have le := le_of_tendsto_of_tendsto' (prod s).norm ((prod (s + d)).norm.mul ((sum.mul_left (3 / 2)).mul_left d).rexp)
    fun t => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
      simp only [factor_eq (re i), norm_mul, norm_exp, Function.comp_apply, ← re_inv_two_sub (re i)]
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
      gcongr ?_ * _ * Real.exp ?_
      · rw [norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sq_add_sq]
        exact Real.sqrt_le_sqrt (by simpa [re] using sq_le_sq.2 far)
      · generalize (2 - ρ i)⁻¹ = w
        simp; linarith
  have shift : Real.exp (d * (3 / 2 * (c / 3 + (0 : ℕ)))) * ‖exp (s * κ)‖ = Real.exp (d * (c / 2 - κ.re)) * ‖exp ((s + d) * κ)‖ := by
    simp [norm_exp, ← Real.exp_add]; ring
  simp only [norm_mul]
  grw [le, mul_assoc, shift]
  linarith

end IsCompletion

end FontaineMazurTheory.Automorphy.Completion
