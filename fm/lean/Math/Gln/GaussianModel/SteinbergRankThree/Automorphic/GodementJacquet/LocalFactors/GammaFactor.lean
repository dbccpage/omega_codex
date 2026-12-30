import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.VerticalPhase
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.FunctionalEquations

namespace SteinbergRankThree.Analysis.Standard

open Filter Topology MeasureTheory Metric ComplexConjugate
open Complex (I exp)

theorem norm_logDeriv_centre {f : ℂ → ℂ} {R M : ℝ} (p : 0 < R) (q : 0 < M) (d : DifferentiableOn ℂ f (ball 0 R)) (n : ∀ z ∈ ball 0 R, f z ≠ 0)
    (l : ∀ z ∈ ball 0 R, ‖f z‖ ≤ Real.exp M * ‖f 0‖) : ‖logDeriv f 0‖ ≤ 4 * M / R := by
  have o : (0 : ℂ) ∈ ball 0 R := mem_ball_self p
  obtain ⟨h, z, D⟩ := ((d.deriv isOpen_ball).div d n).isExactOn_ball.with_val_at 0 0
  have k : DifferentiableOn ℂ h (ball 0 R) := fun z m => (D z m).differentiableAt.differentiableWithinAt
  obtain ⟨c, c₀, e⟩ := (logDeriv_eqOn_iff d k.cexp isOpen_ball (convex_ball 0 R).isPreconnected (by simp) n).1 fun z m => by
    simp [logDeriv_apply, (D z m).cexp.deriv]
  refine (D 0 o).le_of_lip' (by positivity) ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos p)] with s m
  refine le_trans (by simp [z]) ((Complex.borelCaratheodory_zero q k (fun s m => ?_) p (ball_subset_ball (half_le_self p.le) m) z).trans ?_)
  · simpa [e m, e o, z, Complex.norm_exp, mul_comm ‖c‖, c₀] using l s m
  · have m := mem_ball_zero_iff.1 m
    calc _ ≤ 2 * M * ‖s‖ / (R / 2) := by gcongr; linarith
      _ = _ := by rw [sub_zero]; ring

namespace IsGamma

variable {g : ℂ → ℂ} (h : IsGamma g) {m : ℝ} {r : ℝ → ℝ}
include h

theorem slope_eq {c} (e : ∀ᵐ t : ℝ, ‖g (1 / 2 + t * I)‖ = Real.exp (c * t + m)) : c = 0 := by
  by_contra n
  obtain ⟨C, k⟩ := h.far 1
  have p := abs_pos.2 n
  obtain ⟨u, a, b, l⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop C).and
    ((tendsto_exp_mul_div_rpow_atTop (9 / 2) _ p).atTop_mul_const m.exp_pos |>.eventually_gt_atTop C))).exists
  obtain ⟨t, e, x, y⟩ := (volume.dense_of_ae e).exists_mem_open (U := {t | C < |t| ∧ C * |t| ^ (9 / 2 : ℝ) < Real.exp (c * t + m)})
    ((isOpen_lt continuous_const continuous_abs).inter (isOpen_lt (f := fun t : ℝ => C * |t| ^ (9 / 2 : ℝ)) (by fun_prop (disch := norm_num)) (by fun_prop))) (by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity), ← Real.exp_add] at l
      obtain e | e := abs_choice c <;> rw [e] at l
      exacts [⟨u, by simp [abs_of_pos a, b, l]⟩, ⟨-u, by simpa [abs_of_pos a, b] using l⟩])
  have := (k (1 / 2 + t * I) (by norm_num) (by simpa using x.le)).2
  rw [e.out] at this
  norm_num at this; linarith

theorem eventually_rate (b : HasRate (fun t => g (1 / 2 + t * I)) m r) {R : ℝ} (p : 0 < R) :
    ∀ᶠ t in cocompact ℝ, |r t - 3 * Real.log (2 + |t|)| ≤ 20 / R * Real.log (2 + |t|) := by
  obtain ⟨C, k⟩ := h.far (R + 1)
  have sym : Mostly fun s => g s * mirror g s = Real.exp m ^ 2 := mostly_eq (σ := 1 / 2) (Meromorphic.mul h.1 (meromorphic_mirror h.1)) (.const _) <|
    b.norm.mono fun t e => by rw [mirror_half, Complex.mul_conj', e]
  have T : Tendsto (|·|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  filter_upwards [T.eventually_ge_atTop (C + R), T.eventually_ge_atTop (2 + 2 * R),
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 T)).eventually_ge_atTop (2 * (C + 5 + 3 * R - m))] with t t₁ t₂ (t₃ : _ ≤ Real.log _)
  have x₀ : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith)
  set x := Real.log (2 + |t|)
  have near (z : ℂ) (a : z ∈ ball 0 R) : |z.re| ≤ R ∧ |t| - R ≤ |t + z.im| ∧ |t + z.im| ≤ |t| + R := by
    have := mem_ball_zero_iff.1 a; have := z.abs_re_le_norm; have := z.abs_im_le_norm; grind
  have far (z) (a : z ∈ ball 0 R) := k (1 / 2 + t * I + z) (by have := (near z a).1; norm_num; grind) (by have := near z a; norm_num; linarith)
  have D (z) (a : z ∈ ball 0 R) := ((far z a).1.differentiableAt.hasDerivAt.comp_const_add _ z).fun_mul (hasDerivAt_mul_const (3 * x : ℂ)).cexp
  have one (z) (a : z ∈ ball 0 R) := sym.eq ((far z a).1.continuousAt.mul (analyticAt_mirror (f := g) (by
    convert (far (-conj z) (by simpa using a)).1 using 1; simp [map_ofNat]; ring)).continuousAt) continuousAt_const
  have o : (0 : ℂ) ∈ ball 0 R := mem_ball_self p
  have e : ‖g (1 / 2 + t * I)‖ = Real.exp m := by
    have := one 0 o
    rw [add_zero, mirror_half, Complex.mul_conj'] at this
    exact (sq_eq_sq₀ (norm_nonneg _) m.exp_nonneg).1 (mod_cast this)
  convert norm_logDeriv_centre (M := 5 * x) p (by positivity) (fun z a => (D z a).differentiableAt.differentiableWithinAt)
    (fun z a => mul_ne_zero (left_ne_zero_of_mul ((one z a).trans_ne (by simp))) (Complex.exp_ne_zero _)) fun z a => ?_ using 1
  · have l := b.logDeriv_eq (t := t) (by simpa using (far 0 o).1)
    have n : g (1 / 2 + t * I) ≠ 0 := norm_ne_zero_iff.1 (e ▸ m.exp_ne_zero)
    rw [logDeriv_apply, (D 0 o).deriv]
    simp only [add_zero, zero_mul, Complex.exp_zero, mul_one, one_mul, add_div, ← logDeriv_apply, l, mul_div_cancel_left₀ _ n]
    rw [abs_sub_comm, neg_add_eq_sub]; norm_cast
  · ring
  · obtain ⟨z₁, z₂, z₃⟩ := near z a
    have q : 0 < |t + z.im| := by linarith
    have u {a b : ℝ} (p : 0 < a) (l : a ≤ 2 * b) : Real.log a - Real.log b ≤ 1 := by
      have q : 0 < b := by linarith
      rw [← Real.log_div p.ne' q.ne']; linarith [Real.log_le_sub_one_of_pos (div_pos p q), (div_le_iff₀ q).2 l]
    have u₁ : _ - x ≤ 1 := u q (by linarith)
    have u₂ : x - Real.log |t + z.im| ≤ 1 := u (by positivity) (by linarith)
    have l := (far z a).2
    rw [show (1 / 2 + t * I + z).im = t + z.im by simp, Real.rpow_def_of_pos q] at l
    grw [norm_mul, l, show C ≤ Real.exp C by linarith [Real.add_one_le_exp C]]
    simp only [norm_mul, add_zero, e, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    have := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul z₁ (abs_sub_le_iff.2 ⟨u₁, u₂⟩) (abs_nonneg _) p.le))
    generalize Real.log |t + z.im| = y at *
    norm_num; linarith

theorem rate (b : HasRate (fun t => g (1 / 2 + t * I)) m r) {δ : ℝ} (p : 0 < δ) :
    ∃ C, ∀ t, |r t - 3 * Real.log (2 + |t|)| ≤ δ * Real.log (2 + |t|) + C := by
  obtain ⟨K, c, k⟩ := mem_cocompact.1 (h.eventually_rate b (R := 20 / δ) (by positivity))
  have := b.continuous
  obtain ⟨C, l⟩ := (c.image (f := fun t => |r t - 3 * Real.log (2 + |t|)| - δ * Real.log (2 + |t|)) (by fun_prop (disch := intro; positivity))).bddAbove
  refine ⟨max C 0, fun t => ?_⟩
  by_cases m : t ∈ K
  · linarith [l ⟨t, m, rfl⟩, le_max_left C 0]
  · exact (k m).out.trans (by simp)

end IsGamma

end SteinbergRankThree.Analysis.Standard
