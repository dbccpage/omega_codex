import Mathlib

namespace QuaternionForms.Walls.Brackets
open Set Filter Topology Metric
open scoped ContDiff

variable {κ E : Type} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem concaveOn_of_touch {O : Set E} {F : E → ℝ} (o : Convex ℝ O) (t : ∀ z ∈ O, ∃ l : E →L[ℝ] ℝ, ∀ y ∈ O, F y ≤ F z + (l y - l z)) :
    ConcaveOn ℝ O F := by
  refine ⟨o, fun x hx y hy a b ha hb e => ?_⟩
  obtain ⟨l, hl⟩ := t _ (o hx hy ha hb e)
  have h₁ := mul_le_mul_of_nonneg_left (hl x hx) ha
  have h₂ := mul_le_mul_of_nonneg_left (hl y hy) hb
  simp only [map_add, map_smul, smul_eq_mul] at *
  obtain rfl : a = 1 - b := by linarith
  linarith

def quad (y : κ → ℝ) : ℝ := ∑ a, y a ^ 2

theorem quad_nonneg (y : κ → ℝ) : 0 ≤ quad y := by unfold quad; positivity

@[fun_prop] theorem continuous_quad : Continuous (quad (κ := κ)) := by unfold quad; fun_prop

theorem norm_sq_le_quad (y : κ → ℝ) : ‖y‖ ^ 2 ≤ quad y := by
  rw [← Real.le_sqrt (norm_nonneg _) (quad_nonneg y), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun a => Real.abs_le_sqrt (Finset.single_le_sum (f := fun a => y a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))

theorem quad_sub (z : κ → ℝ) : ∃ l : (κ → ℝ) →L[ℝ] ℝ, ∀ y, quad (y - z) = quad y - quad z - (l y - l z) := by
  refine ⟨∑ a, (2 * z a) • .proj a, fun y => ?_⟩
  simp only [quad, sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp; ring

theorem quad_sub_le (y z w : κ → ℝ) : quad (y - z) ≤ 2 * quad (y - w) + 2 * quad (z - w) := by
  simp only [quad, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
  exact Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (y a + z a - 2 * w a)]

variable {G : (κ → ℝ) → ℝ}

theorem taylor_le (d : ContDiff ℝ ∞ G) {O} (o : Convex ℝ O) {C} (b : ∀ y ∈ O, ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ C) {y z} (hy : y ∈ O) (hz : z ∈ O) :
    G y ≤ G z + (fderiv ℝ G z y - fderiv ℝ G z z) + C * quad (y - z) := by
  have c : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ G) y)).trans (b y hy)
  have d' := (contDiff_infty_iff_fderiv.1 d)
  have := (convex_segment z y).norm_image_sub_le_of_norm_fderiv_le' (f := G) (φ := fderiv ℝ G z) (C := C * ‖y - z‖) (fun x _ => d'.1 x)
    (fun x hx => (o.norm_image_sub_le_of_norm_fderiv_le (fun x _ => d'.2.differentiable (by simp) x) b hz (o.segment_subset hz hy hx)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) c)) (left_mem_segment ..) (right_mem_segment ..)
  rw [map_sub] at this
  linarith [(le_abs_self _).trans this, mul_le_mul_of_nonneg_left (norm_sq_le_quad (y - z)) c]

theorem continuous_hessian (d : ContDiff ℝ ∞ G) : Continuous fun y => ‖fderiv ℝ (fderiv ℝ G) y‖ :=
  Continuous.norm (f := fderiv ℝ (fderiv ℝ G)) ((contDiff_infty_iff_fderiv.1 d).2.continuous_fderiv (by simp))

theorem exists_taylor_le (d : ContDiff ℝ ∞ G) (R : ℝ) : ∃ C > 0, ∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R,
    G y ≤ G z + (fderiv ℝ G z y - fderiv ℝ G z z) + C * quad (y - z) := by
  obtain ⟨C, b⟩ := (isCompact_closedBall (0 : κ → ℝ) R).bddAbove_image (continuous_hessian d).continuousOn
  exact ⟨max C 1, by positivity, fun y hy z hz =>
    taylor_le d (convex_ball 0 R) (fun y hy => le_max_of_le_left (b ⟨y, ball_subset_closedBall hy, rfl⟩)) hy hz⟩

theorem concaveOn_quad (w : κ → ℝ) {C : ℝ} (c : 0 ≤ C) (r : ℝ) : ConcaveOn ℝ univ fun y => C * (r - quad (y - w)) := by
  refine concaveOn_of_touch convex_univ fun z _ => ?_
  obtain ⟨l, hl⟩ := quad_sub (z - w)
  refine ⟨-C • l, fun y _ => ?_⟩
  have := mul_nonneg c (quad_nonneg (y - w - (z - w)))
  simp only [hl, map_sub] at this
  simp only [smul_apply, smul_eq_mul]
  linarith

theorem exists_concaveOn (d : ContDiff ℝ ∞ G) (R : ℝ) : ∃ C > 0, ConcaveOn ℝ (ball 0 R) fun y => G y - C * quad y := by
  obtain ⟨C, c, t⟩ := exists_taylor_le d R
  refine ⟨C, c, concaveOn_of_touch (convex_ball ..) fun z hz => ?_⟩
  obtain ⟨l, hl⟩ := quad_sub z
  refine ⟨fderiv ℝ G z - C • l, fun y hy => ?_⟩
  have := t y hy z hz
  simp only [hl, smul_apply, sub_apply, smul_eq_mul] at *
  linarith

theorem exists_concaveOn_of_flat (d : ContDiff ℝ ∞ G) {w} (e : fderiv ℝ (fderiv ℝ G) w = 0) (R : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ C > 0, ∃ r > 0, ConcaveOn ℝ (ball 0 R) fun y => G y - ε * quad y + min (C * (r - quad (y - w))) 0 := by
  obtain ⟨C, c, t⟩ := exists_taylor_le d R
  obtain ⟨δ, δ₀, b⟩ := Metric.eventually_nhds_iff_ball.1 (((continuous_hessian d).tendsto w).eventually_le_const
    (by rwa [e, ContinuousLinearMap.opNorm_zero] : _ < ε))
  have near {y} (h : quad (y - w) < δ ^ 2) : y ∈ ball w δ :=
    mem_ball_iff_norm.2 (lt_of_pow_lt_pow_left₀ 2 δ₀.le ((norm_sq_le_quad _).trans_lt h))
  refine ⟨4 * C, by positivity, δ ^ 2 / 3, by positivity, concaveOn_of_touch (convex_ball ..) fun z hz => ?_⟩
  obtain ⟨l, hl⟩ := quad_sub z
  obtain ⟨k, hk⟩ := quad_sub w
  rcases le_total (δ ^ 2 / 3) (quad (z - w)) with h | h
  · refine ⟨fderiv ℝ G z - (ε + 4 * C) • l + (4 * C) • k, fun y hy => ?_⟩
    have h₁ := t y hy z hz
    have h₂ := mul_nonneg (by positivity : 0 ≤ ε + 3 * C) (quad_nonneg (y - z))
    have h₃ := min_le_left (4 * C * (δ ^ 2 / 3 - quad (y - w))) 0
    rw [min_eq_left (a := _ * (_ - quad (z - w))) (by nlinarith)]
    simp only [hl, hk, smul_apply, sub_apply, add_apply, smul_eq_mul] at *
    linarith
  · refine ⟨fderiv ℝ G z - ε • l, fun y hy => ?_⟩
    have : G y + min (4 * C * (δ ^ 2 / 3 - quad (y - w))) 0 ≤ G z + (fderiv ℝ G z y - fderiv ℝ G z z) + ε * quad (y - z) := by
      rcases lt_or_ge (quad (y - w)) (δ ^ 2) with g | g
      · linarith [min_le_right (4 * C * (δ ^ 2 / 3 - quad (y - w))) 0, taylor_le d (convex_ball ..) b (near g) (near (y := z) (by nlinarith))]
      · nlinarith [min_le_left (4 * C * (δ ^ 2 / 3 - quad (y - w))) 0, t y hy z hz, quad_sub_le y z w, mul_nonneg p.le (quad_nonneg (y - z))]
    rw [min_eq_right (a := _ * (_ - quad (z - w))) (by nlinarith)]
    simp only [hl, smul_apply, sub_apply, smul_eq_mul] at *
    linarith

end QuaternionForms.Walls.Brackets
