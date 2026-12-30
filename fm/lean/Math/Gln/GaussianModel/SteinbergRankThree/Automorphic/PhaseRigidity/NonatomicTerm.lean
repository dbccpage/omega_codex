import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open MeasureTheory Filter Topology Metric FormalMultilinearSeries
open Complex (I)
open scoped Real

theorem dist_circle (a b : Circle) : dist a b = ‖(a - b : ℂ)‖ := dist_eq_norm a.1 b.1

instance instIsIsometricSMulCircle : IsIsometricSMul Circle Circle := ⟨fun c => .of_dist_eq fun a b => by simp [dist_circle, ← mul_sub]⟩

theorem dist_mul_le (a b c d : Circle) : dist (a * b) (c * d) ≤ dist a c + dist b d := by
  grw [dist_triangle _ (c * b), dist_mul_left, mul_comm a, mul_comm c, dist_mul_left]

theorem dist_div_le (a b c d : Circle) : dist (a / b) (c / d) ≤ dist a c + dist b d := by
  grw [div_eq_mul_inv, div_eq_mul_inv, dist_mul_le, ← dist_mul_left (b * d) b⁻¹]
  simp [dist_comm]

theorem dist_exp (a b : ℝ) : dist (Circle.exp a) (Circle.exp b) = ‖(I * (a - b : ℝ)).exp - 1‖ := by
  rw [← dist_mul_left (Circle.exp (-b)), ← Circle.exp_add, ← Circle.exp_add]
  simp [dist_circle, neg_add_eq_sub, mul_comm, -Circle.exp_sub, -Circle.exp_add]

theorem dist_exp_le (a b : ℝ) : dist (Circle.exp a) (Circle.exp b) ≤ |a - b| := (dist_exp a b).trans_le Real.norm_exp_I_mul_ofReal_sub_one_le

theorem le_dist_exp {a b : ℝ} (h : |a - b| ≤ 2) : |a - b| ≤ 2 * dist (Circle.exp a) (Circle.exp b) := by
  grw [dist_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    ← Real.mul_abs_le_abs_sin (by grw [abs_div, abs_two, h, ← Real.two_le_pi]), Real.pi_le_four, abs_div, abs_two]
  linarith

theorem ae_im_ne {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1)) (n : ¬∀ᶠ z in 𝓝 0, f z = f 0) (a : ℝ) :
    ∀ᵐ x : ℝ, (f (Circle.exp (2 * π * x))).im ≠ a := by
  have : AnalyticOnNhd ℝ (fun x : ℝ => (f (Circle.exp (2 * π * x))).im) .univ := fun x _ => by
    have : AnalyticAt ℂ (fun z : ℂ => f (2 * π * z * I).exp) x := (h _ (by simp [Complex.norm_exp])).fun_comp (by fun_prop)
    simpa using! (Complex.imCLM.analyticAt _).comp (this.restrictScalars.comp (Complex.ofRealCLM.analyticAt x))
  rw [← volume.restrict_univ]
  refine ae_restrict_le_codiscreteWithin .univ ((this.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const isPreconnected_univ).resolve_left fun e => n ?_)
  have (s : ℝ) (z) (m : z ∈ ball 0 1) : ‖(s * I * f z).exp‖ ≤ Real.exp (-(s * a)) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ((h.differentiableOn.const_mul _).cexp.diffContOnCl_ball le_rfl)
      (fun z m => ?_) (subset_closure m)
    obtain ⟨x, k⟩ := (Circle.exp_surjective.comp (mul_left_surjective₀ Real.two_pi_pos.ne')) ⟨z, frontier_ball_subset_sphere m⟩
    have : (f z).im = a := congr((f $k).im).symm.trans (e trivial)
    simp [Complex.norm_exp, this]
  obtain ⟨c, e⟩ := (h.mono ball_subset_closedBall).eq_const_of_im_eq_const (c₀ := a) (fun z m => le_antisymm
    (by simpa [Complex.norm_exp] using this (-1) z m) (by simpa [Complex.norm_exp] using this 1 z m)) isOpen_ball (isConnected_ball one_pos)
  filter_upwards [ball_mem_nhds _ one_pos] with z m
  rw [e z m, e 0 (by simp)]

theorem exists_limit {c : ℕ → ℂ} {r ρ : ℝ} (p : ρ ∈ Set.Ioo 0 1) (h : ∀ k, ‖c k‖ ≤ r * ρ ^ k) (zero : c 0 = 0) (n : c ≠ 0) :
    ∃ u : C(Circle, Circle), (∀ z : ℂ, ∀ᵐ y : UnitAddCircle, u y.toCircle ≠ z) ∧ TendstoUniformly (fun K (z : Circle) => Circle.exp (term c K z)) u atTop := by
  have R : 1 < (ofScalars ℂ c).radius := lt_radius_of_isBigO (r := 1) _ one_ne_zero ⟨by linarith [p.1], p.2⟩
    (.of_bound r (.of_forall fun k => by simpa [abs_of_pos p.1] using h k))
  have s := (ofScalars ℂ c).hasFPowerSeriesOnBall (one_pos.trans R)
  have a := s.analyticOnNhd.mono (s := closedBall 0 1) fun z m => mem_eball_zero_iff.2 (lt_of_le_of_lt (by simpa [← ofReal_norm] using m) R)
  have k : Continuous fun z : Circle => (ofScalars ℂ c).sum z := a.continuousOn.comp_continuous continuous_subtype_val (by simp)
  refine ⟨⟨fun z => Circle.exp ((ofScalars ℂ c).sum z).im, by fun_prop⟩, fun z => ?_, ?_⟩
  · rw [← (AddCircle.measurePreserving_mk 1 0).map_eq]
    refine (ae_map_iff (by fun_prop) (isOpen_ne_fun (continuous_subtype_val.comp ((map_continuous _).comp AddCircle.continuous_toCircle))
      continuous_const).measurableSet).2 (ae_restrict_of_ae ?_)
    filter_upwards [ae_all_iff.2 fun m : ℤ => ae_im_ne a (fun e => n <| (ofScalars_series_eq_zero ℂ).1 <| s.hasFPowerSeriesAt.eq_zero_of_eventually <|
      e.mono fun _ e => e.trans (by simp [← s.coeff_zero 0, zero])) (z.arg + m * (2 * π))] with x h e
    obtain ⟨m, e⟩ := Circle.exp_eq_exp.1 ((Circle.exp_arg (Circle.exp _)).symm.trans congr(Circle.exp ($e).arg))
    exact h m (by simpa [AddCircle.toCircle_apply_mk] using e)
  obtain ⟨q, l, u⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 R
  refine Metric.tendstoUniformly_iff.2 fun ε e => ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (Metric.tendstoUniformlyOn_iff.1 (s.tendstoUniformlyOn u) ε e)] with K h z
  refine (dist_exp_le ..).trans_lt ((Complex.abs_im_le_norm (_ - _)).trans_lt ?_)
  rw [Finset.sum_subset (s₂ := .range (K + 1)) (by grind) fun k _ _ => by simp [show k = 0 by grind, zero]]
  simpa [dist_eq_norm, partialSum, mul_comm] using h z (by simpa using l)

end SteinbergRankThree.Analysis.Phase
