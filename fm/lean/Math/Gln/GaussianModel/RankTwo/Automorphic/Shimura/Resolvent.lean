import Gln.GaussianModel.RankTwo.Automorphic.Shimura.HilbertWaveEquationVectors

noncomputable section
namespace Automorphic.Shimura
open Complex InnerProductSpace Filter Topology
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {u : ℕ → H} {M : ℝ} {D : ℂ → ℂ} {z : ℂ}

theorem SatisfiesWaveEquation.summable (h : SatisfiesWaveEquation M fun n m => ⟪u m, u n⟫_ℂ) (p : 0 < M) {w : ℂ} (l : M.log < w.re) : Summable fun n => exp (-w) ^ n • u n := by
  obtain ⟨C, g⟩ := h.growth
  refine .of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.2 (sub_neg.2 l))).mul_left √C) fun n => ?_
  grw [norm_smul, norm_eq_sqrt_re_inner (𝕜 := ℂ) (u n), RCLike.re_le_norm, g n]
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), norm_pow, norm_exp, sub_eq_add_neg, Real.exp_add, Real.exp_log p, neg_re]
  exact le_of_eq (by ring)

theorem SatisfiesWaveEquation.resolvent (h : SatisfiesWaveEquation M fun n m => ⟪u m, u n⟫_ℂ) (p : 0 < M) (ε : ℝ) : ∃ (U : ℂ → H) (B : ℂ → ℝ), Continuous B ∧ ∀ w, 0 < ε * (cosh w).im →
    DifferentiableAt ℂ U w ∧ ε * (cosh w).im * ‖U w‖ ≤ B w ∧ (M.log < w.re → HasSum (fun n => exp (-w) ^ n • u (n + 1)) (U w)) := by
  obtain ⟨V, l, e⟩ := exists_contraction (fun n => u (n + 2) + u n - (ε * I) • u (n + 1)) (fun n => u (n + 2) + u n + (ε * I) • u (n + 1)) fun c => by
    rw [norm_combination, norm_combination]
    refine le_of_eq (congrArg (fun G => √(quad G c).re) (funext₂ fun n m => ?_))
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_mul, conj_ofReal, conj_I]
    linear_combination -2 * ε * I * h.wave n m
  let a (w) := 2 * cosh w + ε * I
  let b (w) := 2 * cosh w - ε * I
  let r (w) := u 0 - exp w • u 1
  refine ⟨fun w => Ring.inverse (a w • 1 - b w • V) (V (r w) - r w), fun w => (‖a w‖ + ‖b w‖) * ‖V (r w) - r w‖ / 8, by fun_prop, fun w q => ?_⟩
  have d : ε * (cosh w).im = (‖a w‖ ^ 2 - ‖b w‖ ^ 2) / 8 := by simp [a, b, Complex.sq_norm, normSq_apply]; ring
  have lt : ‖b w‖ < ‖a w‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have i : IsUnit (a w • 1 - b w • V) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    refine spectrum.mem_resolventSet_of_norm_lt_mul (lt_of_le_of_lt ?_ lt)
    grw [norm_smul, l, show ‖(1 : H →L[ℂ] H)‖ ≤ 1 from ContinuousLinearMap.norm_id_le]; simp
  refine ⟨.clm_apply (.inverse (by fun_prop) i) (by fun_prop), ?_, fun m => ?_⟩
  · have := congr($(Ring.mul_inverse_cancel _ i) (V (r w) - r w))
    rw [mul_apply_eq_comp] at this
    dsimp only; generalize Ring.inverse (a w • 1 - b w • V) _ = x at *
    change a w • x - b w • V x = V (r w) - r w at this
    grw [← this, ← norm_sub_norm_le (a w • x), norm_smul, norm_smul, V.le_of_opNorm_le l, d]
    exact le_of_eq (by ring)
  · have o : exp w * exp (-w) = 1 := by simp [← exp_add]
    have shift {v : ℕ → H} {x} (s : HasSum (fun n => exp (-w) ^ n • v n) x) : HasSum (fun n => exp (-w) ^ n • v (n + 1)) (exp w • (x - v 0)) := by
      simpa [smul_smul, pow_succ', ← mul_assoc, o] using ((hasSum_nat_add_iff' 1).2 s).const_smul (exp w)
    obtain ⟨x, s⟩ := h.summable p m
    set y := exp w • (x - u 0)
    have t : HasSum (fun n => exp (-w) ^ n • (u (n + 2) + u n)) ((2 * cosh w) • y + r w) := by
      convert (shift (shift s)).add s using 1
      · simp
      · rw [two_cosh]; linear_combination (norm := module) o • (x - u 0)
    have := ((t.sub ((shift s).const_smul (ε * I))).mapL V).unique (a₂ := (2 * cosh w) • y + r w + (ε * I) • y) (by
      simpa only [smul_comm (ε * I) (_ ^ _), ← smul_sub, ← smul_add, map_smul, e] using t.add ((shift s).const_smul (ε * I)))
    convert shift s
    dsimp only
    rw [show V (r w) - r w = (a w • 1 - b w • V) y by
      simp only [map_add, map_sub, map_smul, sub_apply, smul_apply, one_apply_eq_self, y, a, b] at this ⊢
      linear_combination (norm := module) this]
    exact congr($(Ring.inverse_mul_cancel _ i) y)

theorem order_pos_of_ray (m : MeromorphicAt D z) {c : ℂ} (n : c ≠ 0) (h : Tendsto (fun t : ℝ => D (z + t * c)) (𝓝[>] 0) (𝓝 0)) : 0 < meromorphicOrderAt D z := by
  have r : Tendsto (fun t : ℝ => z + t * c) (𝓝[>] 0) (𝓝[≠] z) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).inf (tendsto_principal_principal.2 fun t p => by simp [n, p.out.ne'])
  obtain l | l | l := lt_trichotomy (meromorphicOrderAt D z) 0
  · exact (h.not_tendsto (Metric.disjoint_nhds_cobounded 0) ((tendsto_cobounded_of_meromorphicOrderAt_neg l).comp r)).elim
  · obtain ⟨a, n, t⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero m l
    exact (n (tendsto_nhds_unique (t.comp r) h)).elim
  · exact l

theorem im_cosh (w : ℂ) : (cosh w).im = Real.sinh w.re * Real.sin w.im := by simp [cosh, exp_im, Real.sinh_eq]; ring

theorem SatisfiesWaveEquation.tendsto (h : SatisfiesWaveEquation M fun n m => ⟪u m, u n⟫_ℂ) (p : 0 < M) (m : MeromorphicOn D {w | 0 ≤ w.re}) (r : z.re = 0) {σ C : ℝ}
    (f : ∀ J : ℕ, ∃ Λ : ℂ → H →L[ℂ] ℂ, Differentiable ℂ Λ ∧ ‖Λ z‖ ≤ C * √J ∧ ∀ w : ℂ, σ < w.re → HasSum (fun n => exp (-w) ^ n * Λ w (u (n + 1))) (J * D w)) :
    Tendsto (fun t : ℝ => (cosh (z + t * (1 + I))).im * D (z + t * (1 + I))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k, ⟨a, b⟩, -⟩ := existsUnique_zsmul_near_of_pos Real.pi_pos z.im
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one] at a b
  let Ω := Set.Ioi 0 ×ℂ Set.Ioo (k * Real.pi) ((k + 1) * Real.pi)
  have o : IsOpen Ω := isOpen_Ioi.reProdIm isOpen_Ioo
  have q (w) (i : w ∈ Ω) : 0 < (-1) ^ k * (cosh w).im := by
    rw [im_cosh, mul_left_comm, ← Real.sin_sub_int_mul_pi]
    exact mul_pos (Real.sinh_pos_iff.2 i.1) (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 i.2.1) (by linarith [i.2.2]))
  have ray : Tendsto (fun t : ℝ => z + t * (1 + I)) (𝓝[>] 0) (𝓝[Ω] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left inf_le_left, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b)] with t i
    simp [Ω, mem_reProdIm]; grind
  refine .comp (g := fun w => (cosh w).im * D w) (NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_) ray
  obtain ⟨U, B, c, i⟩ := h.resolvent p ((-1) ^ k)
  obtain ⟨J, j, l⟩ := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually ((eventually_gt_atTop 0).and (eventually_gt_atTop (C * |B z| / ε)))).exists
  obtain ⟨Λ, d, n, s⟩ := f J
  have an : AnalyticOnNhd ℂ (fun w => Λ w (U w)) Ω := DifferentiableOn.analyticOnNhd (fun w m => ((d w).clm_apply (i w (q w m)).1).differentiableWithinAt) o
  have zero : ∀ w ∈ Ω, meromorphicOrderAt (fun w => J * D w - Λ w (U w)) w = ⊤ := fun w x => by
    obtain ⟨R, l⟩ := exists_gt (max 0 (max σ M.log))
    simp only [max_lt_iff] at l
    have y : ⟨R, w.im⟩ ∈ Ω := ⟨l.1, x.2⟩
    by_contra t
    refine MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (U := Ω) (fun w x => ((MeromorphicAt.const ..).mul (m w (le_of_lt (α := ℝ) x.1))).sub (an w x).meromorphicAt)
      (((convex_Ioi _).linear_preimage reLm).inter ((convex_Ioo ..).linear_preimage imLm)).isPreconnected x y t
      (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds ?_))
    filter_upwards [o.mem_nhds y, (continuous_re.tendsto ⟨R, w.im⟩).eventually_const_lt l.2.1, (continuous_re.tendsto ⟨R, w.im⟩).eventually_const_lt l.2.2] with w x a b
    exact sub_eq_zero.2 ((s w a).unique (by simpa using ((i w (q w x)).2.2 b).mapL (Λ w)))
  have : ‖Λ z‖ * |B z| < J * ε := by
    dsimp at j l
    grw [n]; nlinarith [Real.mul_self_sqrt J.cast_nonneg, (div_lt_iff₀ e).1 l]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((d.continuous.norm.mul c.abs).tendsto z).eventually_lt_const this),
    nhdsWithin_mono z (s := Ω) (t := {z}ᶜ) (by simp [Ω, mem_reProdIm, r]) (m z r.ge).eventually_analyticAt] with w x l t
  have e : J * D w = Λ w (U w) := sub_eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq
    (((continuousAt_const.mul t.continuousAt).sub (an w x).continuousAt).mono_left nhdsWithin_le_nhds) tendsto_const_nhds (meromorphicOrderAt_eq_top_iff.1 (zero w x)))
  refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ (show ‖Λ w‖ * |B w| < _ from l)) J.cast_nonneg
  grw [← le_abs_self, ← (i w (q w x)).2.1, ← abs_of_pos (q w x), mul_left_comm, ← (Λ w).le_opNorm, ← e]
  simp [mul_left_comm]

theorem order_of_tendsto (m : MeromorphicAt D z) (r : z.re = 0)
    (h : Tendsto (fun t : ℝ => (cosh (z + t * (1 + I))).im * D (z + t * (1 + I))) (𝓝[>] 0) (𝓝 0)) :
    (-1 : ℤ) ≤ meromorphicOrderAt D z ∧ (Real.sin z.im ≠ 0 → 0 ≤ meromorphicOrderAt D z) := by
  have key (n : ℕ) {c : ℝ} (o : c ≠ 0) (s : Tendsto (fun t => (t ^ n)⁻¹ * Real.sin (z.im + t)) (𝓝[>] 0) (𝓝 c)) : (-n : ℤ) ≤ meromorphicOrderAt D z := by
    have a : MeromorphicAt ((· - z) ^ (n + 1)) z := by fun_prop
    have := order_pos_of_ray (a.mul m) (c := 1 + I) (by simp [Complex.ext_iff]) (by
      have := (((s.mul (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right).inv₀ (by simpa)).ofReal.mul_const ((1 + I) ^ (n + 1))).mul h
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin, s.eventually_ne o] with t p q
      have := ofReal_ne_zero.2 (right_ne_zero_of_mul q)
      have := ofReal_ne_zero.2 (Real.sinh_pos_iff.2 p).ne'
      simp [im_cosh, r, mul_pow, -ofReal_sin, -ofReal_sinh]; field_simp; ring)
    rw [meromorphicOrderAt_mul a m, meromorphicOrderAt_pow_id_sub_const] at this
    generalize meromorphicOrderAt D z = k at *
    induction k with
    | top => exact le_top
    | coe k => exact WithTop.coe_le_coe.2 (by have : 0 < ((n + 1 : ℕ) : ℤ) + k := WithTop.coe_lt_coe.1 this; omega)
  have (n : Real.sin z.im ≠ 0) : 0 ≤ meromorphicOrderAt D z := key 0 n ((Continuous.tendsto' (by simp; fun_prop) _ _ (by simp)).mono_left inf_le_left)
  refine ⟨?_, this⟩
  by_cases s : Real.sin z.im = 0
  · exact key 1 (c := Real.cos z.im) (fun c => by simpa [s, c] using Real.sin_sq_add_cos_sq z.im) (by simpa [s] using (Real.hasDerivAt_sin z.im).tendsto_slope_zero_right)
  · exact le_trans (by decide) (this s)

end Automorphic.Shimura
