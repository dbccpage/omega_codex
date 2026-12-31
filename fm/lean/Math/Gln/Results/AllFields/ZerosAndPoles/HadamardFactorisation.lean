import Mathlib

set_option autoImplicit false

open Complex Filter Metric Topology

namespace MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles

theorem exists_factor_at {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f ≠ 0) (a : ℂ) :
    ∃ (n : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g a ≠ 0 ∧ ∀ z, f z = (z - a) ^ n * g z := by
  classical
  have hne : ¬∀ᶠ z in 𝓝 a, f z = 0 := fun h =>
    h0 (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) analyticOnNhd_const h)
  obtain ⟨n, g, hg, hga, hfg⟩ := (hf.analyticAt a).exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  refine ⟨n, fun z => if z = a then g a else f z / (z - a) ^ n, fun z => ?_, by simpa using hga, fun z => ?_⟩
  · rcases eq_or_ne z a with rfl | hz
    · refine hg.differentiableAt.congr_of_eventuallyEq (hfg.mono fun w hw => ?_)
      rcases eq_or_ne w z with rfl | hw'
      · simp
      · simp only [ite_eq_right hw', hw, smul_eq_mul]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 hw'))
    · have hd : DifferentiableAt ℂ (fun w => f w / (w - a) ^ n) z :=
        (hf z).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hz))
      exact hd.congr_of_eventuallyEq ((eventually_ne_nhds hz).mono fun w hw => ite_eq_right hw)
  · rcases eq_or_ne z a with rfl | hz
    · simpa using hfg.self_of_nhds
    · simp only [ite_eq_right hz]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 hz))).symm

theorem exists_zero_free (S : Finset ℂ) : ∀ f : ℂ → ℂ, Differentiable ℂ f → f ≠ 0 → (∀ z, f z = 0 → z ∈ S) →
    ∃ (g : ℂ → ℂ) (R : ℝ), Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧ ∀ z, R ≤ ‖z‖ → ‖g z‖ ≤ ‖f z‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun f hf _ hS => ⟨f, 0, hf, fun z hz => by simpa using hS z hz, fun _ _ => le_rfl⟩
  | insert a S _ ih =>
    intro f hf h0 hS
    obtain ⟨n, g, hg, hga, hfg⟩ := exists_factor_at hf h0 a
    obtain ⟨k, R, hk, hk0, hkg⟩ := ih g hg (fun h => hga (by rw [h]; rfl)) fun z hz => by
      rcases Finset.mem_insert.1 (hS z (by rw [hfg, hz, mul_zero])) with rfl | h
      · exact (hga hz).elim
      · exact h
    refine ⟨k, max R (‖a‖ + 1), hk, hk0, fun z hz => (hkg z ((le_max_left _ _).trans hz)).trans ?_⟩
    have h₁ : 1 ≤ ‖z - a‖ := by linarith [norm_sub_norm_le z a, (le_max_right _ _).trans hz]
    rw [hfg z, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h₁)

theorem exists_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ ∀ z, f z = f 0 * exp (g z) := by
  have hq : Differentiable ℂ fun z => deriv f z / f z := fun z =>
    (hf.analyticAt z).deriv.differentiableAt.div (hf z) (h0 z)
  obtain ⟨g, hg0, hg⟩ := hq.isExactOn_univ.with_val_at 0 0
  have hd : ∀ z, HasDerivAt (fun z => f z * exp (-g z)) 0 z := fun z => by
    have h := (hf z).hasDerivAt.fun_mul (hg z trivial).fun_neg.cexp
    have := h0 z
    have e : deriv f z * exp (-g z) + f z * (exp (-g z) * -(deriv f z / f z)) = 0 := by
      field_simp
      ring
    rwa [e] at h
  refine ⟨g, fun z => (hg z trivial).differentiableAt, hg0, fun z => ?_⟩
  have h : f z * exp (-g z) = f 0 * exp (-g 0) :=
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z 0
  rw [hg0, neg_zero, exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem linear_of_re_le {h : ℂ → ℂ} {L : ℝ} (hd : Differentiable ℂ h) (h0 : h 0 = 0) (hL : 0 < L)
    (hre : ∀ z, (h z).re ≤ L + ‖z‖ ^ (3 / 2 : ℝ)) : ∃ a : ℂ, ∀ z, h z = z * a := by
  have hb : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖h z‖ ≤ 2 * (L + 2 ^ (3 / 2 : ℝ)) * ‖z‖ ^ (3 / 2 : ℝ) := fun z hz => by
    have hz0 : 0 < ‖z‖ := by linarith
    have k := borelCaratheodory_zero (M := L + (2 * ‖z‖) ^ (3 / 2 : ℝ)) (R := 2 * ‖z‖) (z := z) (by positivity)
      hd.differentiableOn (fun v hv => (hre v).trans (by
        have := Real.rpow_le_rpow (norm_nonneg v) (mem_ball_zero_iff.1 hv).le (show (0 : ℝ) ≤ 3 / 2 by norm_num)
        linarith)) (by positivity) (mem_ball_zero_iff.2 (by linarith)) h0
    rw [show 2 * ‖z‖ - ‖z‖ = ‖z‖ by ring, mul_div_cancel_right₀ _ hz0.ne', Real.mul_rpow (by norm_num) hz0.le] at k
    have := Real.one_le_rpow hz (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    nlinarith
  have ds : ∀ u : ℂ → ℂ, Differentiable ℂ u → Differentiable ℂ (dslope u 0) := fun u hu =>
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 hu.differentiableOn)
  have e : ∀ z, h z = z * dslope h 0 0 + z ^ 2 * dslope (dslope h 0) 0 z := fun z => by
    have e₁ := sub_smul_dslope h 0 z
    have e₂ := sub_smul_dslope (dslope h 0) 0 z
    rw [sub_zero, smul_eq_mul] at e₁ e₂
    rw [h0] at e₁
    linear_combination -e₁ - z * e₂
  generalize dslope h 0 0 = a at e
  have hφ := ds _ (ds h hd)
  generalize dslope (dslope h 0) 0 = φ at e hφ
  generalize 2 * (L + 2 ^ (3 / 2 : ℝ)) = C at hb
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  have ht : Tendsto φ (cocompact ℂ) (𝓝 0) := by
    have h₁ : Tendsto (fun z : ℂ => (C + ‖a‖) * ‖z‖ ^ (-(1 / 2 : ℝ))) (cocompact ℂ) (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp hn).const_mul (C + ‖a‖)
    refine squeeze_zero_norm' ((hn.eventually_ge_atTop 1).mono fun z hz => ?_) h₁
    have hz0 : 0 < ‖z‖ := by linarith
    have e₁ : ‖z‖ ^ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)) = ‖z‖ ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hz0]
      norm_num
    have e₂ : ‖z‖ ≤ ‖z‖ ^ (3 / 2 : ℝ) :=
      (Real.rpow_one _).ge.trans (Real.rpow_le_rpow_of_exponent_le hz (by norm_num))
    have e₃ : ‖z‖ ^ 2 * ‖φ z‖ ≤ ‖h z‖ + ‖z‖ * ‖a‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul, show z ^ 2 * φ z = h z - z * a by rw [e z]; ring]
      exact norm_sub_le _ _
    refine le_of_mul_le_mul_left ?_ (pow_pos hz0 2)
    rw [mul_left_comm, e₁]
    nlinarith [hb z hz, norm_nonneg a]
  exact ⟨a, fun z => by rw [e z, hφ.apply_eq_of_tendsto_cocompact z ht, mul_zero, add_zero]⟩

theorem infinite_zeros {f : ℂ → ℂ} {K : ℝ} (hf : Differentiable ℂ f) (h0 : f ≠ 0)
    (hK : ∀ z, ‖f z‖ ≤ K * Real.exp (‖z‖ ^ (3 / 2 : ℝ)))
    (ht : Tendsto (fun t : ℝ => ‖f (t * I)‖ * ‖f (-(t * I))‖) atTop (𝓝 0)) : {s | f s = 0}.Infinite := by
  intro hfin
  obtain ⟨g, R, hg, hg0, hgf⟩ := exists_zero_free hfin.toFinset f hf h0 fun z hz => hfin.mem_toFinset.2 hz
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuous.continuousOn
  have hgb : ∀ z, ‖g z‖ ≤ (|K| + |B|) * Real.exp (‖z‖ ^ (3 / 2 : ℝ)) := fun z => by
    have h₁ : 1 ≤ Real.exp (‖z‖ ^ (3 / 2 : ℝ)) := Real.one_le_exp (by positivity)
    have := abs_nonneg K
    have := abs_nonneg B
    rcases le_total R ‖z‖ with h | h
    · nlinarith [hgf z h, hK z, le_abs_self K]
    · nlinarith [hB z (mem_closedBall_zero_iff.2 h), le_abs_self B]
  obtain ⟨h, hh, hh0, hgh⟩ := exists_log hg hg0
  have hp : 0 < ‖g 0‖ := norm_pos_iff.2 (hg0 0)
  obtain ⟨a, ha⟩ := linear_of_re_le (L := (|K| + |B|) / ‖g 0‖ + 1) hh hh0 (by positivity) fun z => by
    have k := hgb z
    rw [hgh z, norm_mul, norm_exp, ← le_div_iff₀' hp, mul_div_right_comm] at k
    rw [← Real.exp_le_exp, Real.exp_add]
    refine k.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [Real.add_one_le_exp ((|K| + |B|) / ‖g 0‖ + 1)]
  have hc : ∀ z, ‖g z‖ * ‖g (-z)‖ = ‖g 0‖ * ‖g 0‖ := fun z => by
    rw [← norm_mul, ← norm_mul, hgh z, hgh (-z), ha, ha, mul_mul_mul_comm, ← exp_add, neg_mul, add_neg_cancel, exp_zero,
      mul_one]
  have : ‖g 0‖ * ‖g 0‖ ≤ 0 := by
    refine ge_of_tendsto ht ((eventually_ge_atTop R).mono fun t htR => ?_)
    have hn : R ≤ ‖(t : ℂ) * I‖ := by simpa using htR.trans (le_abs_self t)
    rw [← hc (t * I)]
    exact mul_le_mul (hgf _ hn) (hgf _ (by rwa [norm_neg])) (norm_nonneg _) (norm_nonneg _)
  exact this.not_gt (mul_pos hp hp)

theorem right_half_plane_of_order_lt_one {f : ℂ → ℂ} {δ K C : ℝ} (hf : Differentiable ℂ f) (hδ : 0 < δ)
    (hK : ∀ s, 1 ≤ ‖s‖ → ‖f s‖ ≤ K * Real.exp (‖s‖ ^ (1 - δ))) (him : ∀ t : ℝ, ‖f (t * I)‖ ≤ C) {z : ℂ}
    (hz : 0 ≤ z.re) : ‖f z‖ ≤ C := by
  suffices ∀ᶠ ε : ℝ in 𝓝[<] 0, ‖exp (ε * z) * f z‖ ≤ C by
    refine le_of_tendsto (Tendsto.mono_left ?_ nhdsWithin_le_nhds) this
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [self_mem_nhdsWithin] with ε ε₀
  replace ε₀ : ε < 0 := ε₀
  have hgn : ∀ z : ℂ, ‖exp (ε * z) * f z‖ = Real.exp (ε * z.re) * ‖f z‖ := fun z => by
    rw [norm_mul, norm_exp, re_ofReal_mul]
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real (f := fun z => exp (ε * z) * f z)
    (Differentiable.diffContOnCl (by fun_prop)) ⟨1 - δ, by linarith, 1, .of_bound K ?_⟩ ⟨|K|, ?_⟩ (fun y => ?_) hz
  · refine eventually_inf_principal.2 ((eventually_cobounded_le_norm 1).mono fun w hw hw' => ?_)
    rw [hgn, one_mul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ε₀.le (le_of_lt hw')))).trans (hK w hw)
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds (neg_pos.2 ε₀))]
      with x hx hx'
    have hx0 : 0 < x := by linarith
    have hn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have k := hK x (by rwa [hn])
    rw [hn, show 1 - δ = -δ + 1 by ring, Real.rpow_add_one hx0.ne'] at k
    have k' : Real.exp (ε * x) * Real.exp (x ^ (-δ) * x) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      nlinarith
    rw [hgn, ofReal_re]
    calc Real.exp (ε * x) * ‖f x‖ ≤ Real.exp (ε * x) * (|K| * Real.exp (x ^ (-δ) * x)) :=
          mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le))
            (Real.exp_pos _).le
      _ ≤ |K| := by
          rw [mul_left_comm]
          exact mul_le_of_le_one_right (abs_nonneg K) k'
  · rw [hgn, re_ofReal_mul, I_re, mul_zero, mul_zero, Real.exp_zero, one_mul]
    exact him y

theorem const_of_order_lt_one {f : ℂ → ℂ} {δ K C : ℝ} (hf : Differentiable ℂ f) (hδ : 0 < δ)
    (hK : ∀ s, 1 ≤ ‖s‖ → ‖f s‖ ≤ K * Real.exp (‖s‖ ^ (1 - δ))) (him : ∀ t : ℝ, ‖f (t * I)‖ ≤ C) (z w : ℂ) :
    f z = f w := by
  refine hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩) z w
  rintro _ ⟨s, rfl⟩
  rcases le_total 0 s.re with h | h
  · exact right_half_plane_of_order_lt_one hf hδ hK him h
  · have := right_half_plane_of_order_lt_one (f := fun u => f (-u)) (K := K) (C := C) (z := -s) (by fun_prop) hδ
      (fun u hu => by simpa using hK (-u) (by rwa [norm_neg])) (fun t => by simpa using him (-t)) (by simpa using h)
    simpa using this

end MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
