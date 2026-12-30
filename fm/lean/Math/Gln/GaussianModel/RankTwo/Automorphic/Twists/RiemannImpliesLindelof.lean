import Mathlib

namespace Automorphic.Twists
open Complex Metric Set Filter Topology

variable {r r₁ η σ σ' R : ℝ}

theorem exists_log {E : ℂ → ℂ} (p : 0 < r) (d : DifferentiableOn ℂ E (ball 0 r)) (n : ∀ z ∈ ball 0 r, E z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 0 ∧ ∀ z ∈ ball 0 r, ‖E z‖ = Real.exp (g z).re * ‖E 0‖ := by
  obtain ⟨g, o, e⟩ := ((d.deriv isOpen_ball).fun_div d n).isExactOn_ball.with_val_at 0 0
  have k (z) (h : z ∈ ball 0 r) := (e z h).fun_neg.cexp.fun_mul (d.hasDerivAt (isOpen_ball.mem_nhds h))
  refine ⟨g, fun z h => (e z h).differentiableAt.differentiableWithinAt, o, fun z h => ?_⟩
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected (fun z h => (k z h).differentiableAt.differentiableWithinAt)
    (fun z h => by have := n z h; rw [(k z h).deriv]; field_simp; simp) h (mem_ball_self p)
  rw [o, neg_zero, exp_zero, one_mul, exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)] at this
  rw [this, norm_mul, norm_exp]

theorem three_circles (a : 2 ≤ r₁) (b : r₁ < r) (p : 0 < η) : ∀ᶠ M in atTop, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) → g 0 = 0 →
    (∀ z ∈ ball 0 r, (g z).re ≤ M) → (∀ z ∈ ball 0 2, (g z).re ≤ 2) → ∀ z, ‖z‖ ∈ Icc 1 r₁ → ‖g z‖ ≤ η * M := by
  obtain ⟨ρ, u, v⟩ := exists_between b
  have ρ₀ : 0 < ρ := by linarith
  have l : 0 < ρ.log := Real.log_pos (by linarith)
  have t : r₁.log / ρ.log < 1 := (div_lt_one l).2 (by gcongr)
  have := sub_pos.2 v
  obtain ⟨B, B₀, e⟩ : ∃ B > 0, B = 2 * ρ / (r - ρ) := ⟨_, by positivity, rfl⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop B₀).eventually ((eventually_ge_atTop 1).and
    ((tendsto_rpow_neg_atTop (sub_pos.2 t)).eventually_le_const (show 0 < η / (4 * B) by positivity)))] with M M₀ ⟨M₁, M₂⟩ g d o far near z m
  simp only [id, neg_sub] at M₁ M₂
  have le {w : ℂ} (h : w.re ≤ ρ.log) : ‖exp w‖ ≤ ρ := by rwa [norm_exp, ← Real.le_log_iff_exp_le ρ₀]
  have mem {w : ℂ} (h : w.re ≤ ρ.log) : exp w ∈ ball 0 r := mem_ball_zero_iff.2 ((le h).trans_lt v)
  have outer {w : ℂ} (h : w.re ≤ ρ.log) : ‖g (exp w)‖ ≤ B * M := (borelCaratheodory_zero M₀ d far (ρ₀.trans v) (mem h) o).trans <| by
    rw [e, div_mul_eq_mul_div, mul_right_comm]; gcongr <;> exact le h
  have z₀ := one_pos.trans_le m.1
  have z₁ := Real.log_nonneg m.1
  have := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := g ∘ exp) (z := log z) (a := 4) l
    ⟨by rwa [log_re], by grw [log_re, m.2, u]⟩
    ((d.comp differentiable_exp.differentiableOn fun w h => mem (closure_lt_subset_le continuous_re continuous_const
      (closure_mono (fun _ => And.right) h))).diffContOnCl) ⟨_, forall_mem_image.2 fun w h => outer h.2⟩ (fun w (h : w.re = 0) =>
      (borelCaratheodory_zero two_pos (d.mono (ball_subset_ball (by linarith))) near two_pos (by simp [norm_exp, h]) o).trans
        (by norm_num [norm_exp, h])) fun w h => outer (le_of_eq h)
  rw [Function.comp, exp_log (norm_pos_iff.1 z₀), log_re, sub_zero, sub_zero] at this
  calc _ ≤ _ := this
    _ ≤ 4 ^ (1 : ℝ) * (B * M) ^ (r₁.log / ρ.log - 1 + 1) := by
      rw [sub_add_cancel]; gcongr; exacts [by norm_num, sub_le_self _ (by positivity), m.2]
    _ ≤ _ := by grw [Real.rpow_add_one (by positivity), M₂, Real.rpow_one]; field_simp; rfl

theorem lindelof (l : σ < σ') (u : σ' ≤ R) (p : 0 < η) (k : ℕ) : ∃ C > 0, ∀ (L : ℂ → ℂ) (Q : ℝ), 1 ≤ Q → DifferentiableOn ℂ L {s | σ < s.re} →
    (∀ s : ℂ, σ < s.re → L s ≠ 0 ∧ ‖L s‖ ≤ (Q * (1 + |s.im|)) ^ k) → (∀ s : ℂ, R ≤ s.re → ‖L s - 1‖ ≤ 1 / 2) →
    ∀ s : ℂ, s.re ∈ Icc σ' R → ‖L s‖ ≤ C * (Q * (1 + |s.im|)) ^ η := by
  set r := R + 2 - σ with e
  have r₂ : 2 < r := by linarith
  have r₀ := two_pos.trans r₂
  obtain ⟨M, h, big⟩ := ((eventually_forall_ge_atTop.2 (three_circles (r₁ := R + 2 - σ') (r := r) (η := η / (k + 1)) (by linarith) (by linarith)
    (by positivity))).and (Real.tendsto_exp_atTop.eventually_ge_atTop (2 * (1 + r) ^ k))).exists
  refine ⟨Real.exp (η / (k + 1) * M) * (3 / 2), by positivity, fun L Q o d b one s m => ?_⟩
  let c : ℂ := ⟨R + 2, s.im⟩
  have re {z : ℂ} {r} (h : z ∈ ball 0 r) : R + 2 - r < (c + z).re := by
    have := (abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 h))).1
    simp [c]; linarith
  have mem {z : ℂ} (h : z ∈ ball 0 r) : σ < (c + z).re := by linarith [re h]
  have near {z : ℂ} (h : z ∈ ball 0 2) : ‖L (c + z)‖ ∈ Icc (1 / 2) (3 / 2) := by
    have := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (one (c + z) (by linarith [re h])))
    rw [norm_one] at this
    constructor <;> linarith
  obtain ⟨c₁, c₂⟩ := near (mem_ball_self two_pos)
  obtain ⟨g, dg, g₀, eq⟩ := exists_log (E := fun z => L (c + z)) r₀ (d.comp (by fun_prop) fun z => mem) fun z h => (b _ (mem h)).1
  set T := Q * (1 + |s.im|)
  have T₁ : 1 ≤ T := one_le_mul_of_one_le_of_one_le o (by simp)
  have T₀ := one_pos.trans_le T₁
  have n : ‖s - c‖ = R + 2 - s.re := by
    rw [← dist_eq_norm', dist_of_im_eq (z := c) (w := s) rfl]; exact abs_of_nonneg (by linarith [m.2])
  have := h (M + (k + 1 : ℕ) * T.log) (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_nonneg T₁))) g dg g₀ (fun z i => ?_) (fun z i => ?_)
    (s - c) (by rw [n]; constructor <;> linarith [m.1, m.2])
  · nth_rw 1 [← add_sub_cancel c s]
    grw [eq _ (mem_ball_zero_iff.2 (by linarith [m.1])), c₂, re_le_norm, this, Real.rpow_def_of_pos T₀, mul_right_comm, ← Real.exp_add]
    gcongr Real.exp ?_ * _
    push_cast; field_simp; rfl
  · have : ‖L (c + z)‖ ≤ (1 + r) ^ k * T ^ (k + 1) := by
      grw [(b _ (mem i)).2, ← pow_le_pow_right₀ T₁ k.le_succ, ← mul_pow, mul_left_comm]
      gcongr (Q * ?_) ^ k
      change 1 + |s.im + z.im| ≤ _
      nlinarith [abs_add_le s.im z.im, abs_im_le_norm z, mem_ball_zero_iff.1 i, abs_nonneg s.im]
    grw [eq z i, ← c₁] at this
    grw [← Real.exp_le_exp, Real.exp_add, Real.exp_nat_mul, Real.exp_log T₀, ← big]
    linarith
  · have := (near i).2
    grw [eq z (ball_subset_ball r₂.le i), ← c₁, ← Real.add_one_le_exp] at this
    linarith

end Automorphic.Twists
