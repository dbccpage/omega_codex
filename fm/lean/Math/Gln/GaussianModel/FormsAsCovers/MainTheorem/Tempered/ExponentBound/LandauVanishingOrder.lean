import Mathlib

namespace FormsAsCovers.Summit.Tempered.Quarter

open Complex Metric Filter Topology Finset
open scoped ComplexOrder Nat

variable {F G Λ h : ℂ → ℂ} {a : ℕ → ℂ} {c : ℂ} {r M : ℝ}

theorem exists_log (hol : Differentiable ℂ F) (pos : 0 < r) (ne : ∀ s ∈ ball c r, F s ≠ 0) :
    ∃ h : ℂ → ℂ, h c = 0 ∧ ∀ s ∈ ball c r, HasDerivAt h (deriv F s / F s) s ∧ F s = F c * exp (h s) := by
  obtain ⟨h, zero, d⟩ := (hol.deriv.differentiableOn.div hol.differentiableOn ne).isExactOn_ball.with_val_at c 0
  have flat s m : HasDerivAt (fun s => F s / exp (h s)) 0 s := ((hol s).hasDerivAt.div (d s m).cexp (exp_ne_zero _)).congr_deriv <| by
    have := ne s m; dsimp; field_simp; ring
  refine ⟨h, zero, fun s m => ⟨d s m, ?_⟩⟩
  simpa [zero, div_eq_iff] using isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (fun s m => (flat s m).differentiableAt.differentiableWithinAt) (fun s m => (flat s m).deriv) m (mem_ball_self pos)

theorem coefficient_low (pos : 0 ≤ a) (conv : LSeries.abscissaOfAbsConv a < (3 : ℝ)) (zero : h 3 = 0)
    (e : deriv h =ᶠ[𝓝 3] (fun s => s⁻¹ + (s - 1)⁻¹) + deriv (LSeries a)) (pr : 0 ≤ r) (le : r ≤ 3) (k : ℕ) :
    -(2 * 3 ^ k) ≤ ((k ! : ℂ)⁻¹ * ((-r) ^ k * iteratedDeriv k h 3)).re := by
  obtain _ | k := k
  · simp [zero]
  have far s (m : s ∈ closedBall (3 : ℂ) 1) : 1 ≤ ‖s‖ ∧ 1 ≤ ‖s - 1‖ := by
    have := (abs_le.1 ((abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 m))).1
    constructor <;> refine le_trans ?_ (re_le_norm _) <;> norm_num at this ⊢ <;> linarith
  have smooth s (m : s ∈ closedBall (3 : ℂ) 1) : AnalyticAt ℂ (fun s : ℂ => s⁻¹ + (s - 1)⁻¹) s := by
    have := norm_pos_iff.1 (one_pos.trans_le (far s m).1); have := norm_pos_iff.1 (one_pos.trans_le (far s m).2); fun_prop (disch := assumption)
  have pole := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := 2) k one_pos
    (DifferentiableOn.diffContOnCl_ball (fun s m => (smooth s m).differentiableWithinAt) subset_rfl) fun s m => by
      obtain ⟨x, y⟩ := far s (sphere_subset_closedBall m); grw [norm_add_le, norm_inv, norm_inv, ← x, ← y]; norm_num
  have main := mul_nonneg (zero_le_real.2 (show 0 ≤ r ^ (k + 1) / (k + 1)! by positivity)) (LSeries.iteratedDeriv_alternating pos conv (k + 1))
  rw [iteratedDeriv_succ', e.iteratedDeriv_eq, iteratedDeriv_add (smooth 3 (by simp)).contDiffAt (LSeries_analyticOnNhd a 3 (by simpa using conv)).deriv.contDiffAt,
    ← iteratedDeriv_succ', mul_add, mul_add, add_re]
  refine le_add_of_le_of_nonneg (neg_le_of_abs_le ?_) ((le_def.1 main).1.trans_eq (congrArg re (by rw [neg_pow (r : ℂ)]; push_cast; ring)))
  grw [abs_re_le_norm, norm_mul, norm_mul, pole, norm_pow, norm_neg, norm_inv, Complex.norm_of_nonneg pr, Complex.norm_natCast, le, ← k.factorial_le k.le_succ]
  exact le_of_eq (by simp; field_simp)

theorem order_le {d Q : ℕ} (one : 1 ≤ Q) (hol : Differentiable ℂ F) (ne : ∀ s : ℂ, 1 / 2 < s.re → F s ≠ 0) (pos : 0 ≤ a)
    (euler : ∀ s : ℂ, 2 < s.re → LSeriesSummable a s ∧ F s = s * (s - 1) * exp (LSeries a s))
    (bound : ∀ s ∈ ball 3 (5 / 2), ‖F s‖ ≤ (‖s - 1 / 2‖ * Q) ^ d) : d ≤ 4 * 3 ^ (57600 * Q ^ 4) := by
  obtain rfl | pd := d.eq_zero_or_pos
  · simp
  have one' : (1 : ℝ) ≤ Q := mod_cast one
  have conv {x : ℝ} (l : 2 < x) : LSeries.abscissaOfAbsConv a < x :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 2) fun y l => (euler y l).1).trans_lt (EReal.coe_lt_coe_iff.2 l)
  obtain ⟨h, zero, log⟩ := exists_log (c := 3) (r := 5 / 2) hol (by simp) fun s m => ne s <| by
    have := (abs_lt.1 ((abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 m))).1; norm_num at this; linarith
  have diff : DifferentiableOn ℂ h (ball 3 (5 / 2)) := fun s m => (log s m).1.differentiableAt.differentiableWithinAt
  have big : 1 ≤ ‖F 3‖ := by
    have : 0 ≤ (LSeries a 3).re := by simpa using (le_def.1 (LSeries.iteratedDeriv_alternating pos (conv (x := 3) (by norm_num)) 0)).1
    rw [(euler 3 (by norm_num)).2]; norm_num [norm_exp]; linarith [Real.one_le_exp this]
  have top s (m : s ∈ ball 3 (5 / 2)) : (h s).re ≤ d * (‖s - 1 / 2‖ * Q - 1) := Real.exp_le_exp.1 <| by
    rw [Real.exp_nat_mul]
    refine le_trans ?_ ((bound s m).trans (pow_le_pow_left₀ (by positivity) (by simpa using Real.add_one_le_exp (‖s - 1 / 2‖ * Q - 1)) _))
    grw [(log s m).2, norm_mul, ← big, norm_exp, one_mul]
  obtain ⟨δ, pδ, small, eδ⟩ : ∃ δ > (0 : ℝ), δ ≤ 4⁻¹ ∧ δ = (4 * Q : ℝ)⁻¹ := ⟨_, by positivity, by grw [← one', mul_one], rfl⟩
  have circle s (m : s ∈ sphere (3 : ℂ) (5 / 2 - δ)) : ‖h s‖ ≤ 100 * Q ^ 2 * d := by
    rw [mem_sphere_iff_norm] at m
    have := borelCaratheodory_zero (f := fun z => h (z + 3)) (M := d * (5 * Q)) (R := 5 / 2) (z := s - 3) (by positivity)
      (diff.comp (by fun_prop) fun z m => by simpa using m) (fun z m => (top _ (by simpa using m)).trans (by
        grw [add_sub_assoc, norm_add_le, (mem_ball_zero_iff.1 m).le]; gcongr; norm_num)) (by simp) (by simpa [m]) (by simpa)
    rw [sub_add_cancel, m, sub_sub_cancel] at this
    grw [this, sub_le_self _ pδ.le, eδ]; exact le_of_eq (by field_simp; ring)
  have size : ‖((5 / 2 - 2 * δ : ℝ) : ℂ)‖ = 5 / 2 - 2 * δ := Complex.norm_of_nonneg (by linarith)
  have inside : (3 - (5 / 2 - 2 * δ : ℝ) : ℂ) ∈ ball 3 (5 / 2) := by rw [mem_ball_iff_norm', sub_sub_cancel, size]; linarith
  have sum := hasSum_re (hasSum_taylorSeries_on_ball diff inside)
  simp only [sub_sub_cancel_left, smul_eq_mul] at sum
  obtain ⟨T, eT⟩ : ∃ T, T = 57600 * Q ^ 4 := ⟨_, rfl⟩
  have pθ : 0 ≤ 1 - δ / 3 := by linarith
  have tail := hasSum_le (fun k => neg_le_of_abs_le (by
    have p : 0 < 5 / 2 - δ := by linarith
    have le : 5 / 2 - 2 * δ ≤ (1 - δ / 3) * (5 / 2 - δ) := by nlinarith
    grw [abs_re_le_norm, norm_mul, norm_mul, norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ p
      (diff.diffContOnCl_ball (closedBall_subset_ball (by linarith))) circle, norm_pow, norm_neg, size.trans_le le, norm_inv, Complex.norm_natCast, mul_pow, pow_add (1 - δ / 3)]
    generalize 5 / 2 - δ = x at p; generalize 1 - δ / 3 = y; exact le_of_eq (by field_simp)))
    ((hasSum_geometric_of_lt_one pθ (by linarith)).mul_left (100 * Q ^ 2 * d * (1 - δ / 3) ^ T)).neg ((hasSum_nat_add_iff' T).2 sum)
  have head := sum_le_sum (s := range T) fun k _ => coefficient_low (r := 5 / 2 - 2 * δ) pos (conv (by norm_num)) zero (by
    have right : ∀ᶠ s : ℂ in 𝓝 3, 2 < s.re := continuous_re.continuousAt.eventually_const_lt (by norm_num)
    filter_upwards [ball_mem_nhds 3 (show (0 : ℝ) < 5 / 2 by simp), right, right.eventually_nhds] with s m l near
    rw [(log s m).1.deriv, (HasDerivAt.congr_of_eventuallyEq (((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).sub_const 1)).fun_mul
      (LSeries_analyticOnNhd a s (conv l)).differentiableAt.hasDerivAt.cexp) (near.mono fun s l => (euler s l).2)).deriv, (euler s l).2]
    have : s ≠ 0 := by rintro rfl; norm_num at l
    have : s - 1 ≠ 0 := sub_ne_zero.2 (by rintro rfl; norm_num at l)
    dsimp; field_simp) (by linarith) (by linarith) k
  rw [sum_neg_distrib, ← mul_sum, geom_sum_eq (by norm_num)] at head
  have decay : (1 - δ / 3) ^ T ≤ (T * (δ / 3))⁻¹ := by
    have : 0 < T := by rw [eT]; positivity
    grw [pow_le_pow_left₀ pθ (Real.one_sub_le_exp_neg _), ← Real.exp_nat_mul, mul_neg, Real.exp_neg, ← Real.add_one_le_exp]; gcongr; simp
  replace decay : 100 * Q ^ 2 * d * (1 - δ / 3) ^ T * (1 - (1 - δ / 3))⁻¹ ≤ d / 4 := by
    grw [sub_sub_cancel, decay, eT, eδ]; exact le_of_eq (by push_cast; field_simp; ring)
  have value := top _ inside
  rw [show (3 - (5 / 2 - 2 * δ : ℝ) - 1 / 2 : ℂ) = (2 * δ : ℝ) by push_cast; ring, Complex.norm_of_nonneg (by positivity),
    show 2 * δ * Q = 1 / 2 by rw [eδ]; field_simp; ring] at value
  rw [← eT]; rify; linarith

open ComplexConjugate in
theorem convexity (hol : Differentiable ℂ Λ) (order : ∃ C, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ 2)) (equation : ∀ s, ‖Λ (1 - conj s)‖ = ‖Λ s‖) (pM : 0 ≤ M)
    (line : ∀ s : ℂ, s.re = 7 → ‖Λ s‖ ≤ ‖s‖ * ‖s - 1‖ * M) {s : ℂ} (lo : -6 ≤ s.re) (hi : s.re ≤ 7) : ‖Λ s‖ ≤ M * ‖s + 20‖ ^ 2 := by
  have far {s : ℂ} (l : -6 ≤ s.re) : 1 ≤ ‖s + 20‖ := (re_le_norm _).trans' (by norm_num; linarith)
  have less {z w : ℂ} (p : 0 ≤ z.re) (l : z.re ≤ w.re) (e : z.im = w.im) : ‖z‖ ≤ ‖w‖ := by rw [norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sq_add_sq, e]; gcongr
  have edge {z s : ℂ} (r : z.re = 7) (l : -6 ≤ s.re) (e : z.im = s.im) (same : ‖Λ z‖ = ‖Λ s‖) : ‖Λ s / (s + 20) ^ 2‖ ≤ M := by
    have := far l
    grw [norm_div, norm_pow, ← same, line z r, less (z := z) (w := s + 20), less (z := z - 1) (w := s + 20)]
    · exact le_of_eq (by field_simp)
    all_goals norm_num [r, e] <;> linarith
  have := far lo
  rw [← div_le_iff₀ (by positivity), ← norm_pow, ← norm_div]
  obtain ⟨C, order⟩ := order
  refine PhragmenLindelof.vertical_strip (f := fun s => Λ s / (s + 20) ^ 2) (DifferentiableOn.diffContOnCl (hol.differentiableOn.div (by fun_prop) fun s m =>
    pow_ne_zero _ (norm_pos_iff.1 (one_pos.trans_le (far (by rw [closure_preimage_re, closure_Ioo (by norm_num)] at m; exact m.1))))))
    ⟨1 / 13, by linarith [Real.pi_gt_three], 400, .of_bound |C| (mem_inf_of_right fun z m => ?_)⟩
    (fun z r => edge (by norm_num [r]) r.ge (by simp) (equation z)) (fun z r => edge r (by linarith) rfl rfl) lo hi
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1 / 13 * |z.im| by positivity)
  change (_ : ℝ) ≤ _
  grw [norm_div, norm_pow, ← far m.1.le, order, le_abs_self C, one_pow, div_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  rw [Complex.sq_norm, normSq_apply]; nlinarith [m.1, m.2, abs_nonneg z.im, sq_abs z.im]

end FormsAsCovers.Summit.Tempered.Quarter
