import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames

open Complex Filter Metric Set Topology

namespace FontaineMazurTheory.Weil.Zeta

structure IsOrderOne (f : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : f 0 ≠ 0
  growth : ∀ a : ℝ, 1 < a → ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ Real.exp (C * R ^ a)

theorem exists_log {g : ℂ → ℂ} {R : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R)) (ne : ∀ z ∈ ball 0 R, g z ≠ 0) :
    ∃ h, DifferentiableOn ℂ h (ball 0 R) ∧ EqOn (exp ∘ h) g (ball 0 R) := by
  obtain ⟨h, hh⟩ := ((hg.deriv isOpen_ball).div hg ne).isExactOn_ball
  have diff : DifferentiableOn ℂ h (ball 0 R) := fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, eq⟩ := (logDeriv_eqOn_iff hg diff.cexp isOpen_ball (convex_ball _ _).isPreconnected
    (fun _ _ => exp_ne_zero _) ne).1 fun z hz => by simp [logDeriv_apply, (hh z hz).cexp.deriv]
  exact ⟨fun z => log c + h z, diff.const_add _, fun z hz => by simp [eq hz, exp_add, exp_log hc]⟩

theorem norm_logDeriv_sub_le {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (ne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (le : ∀ z ∈ ball 0 R, ‖g z‖ ≤ Real.exp M * ‖g 0‖) {s : ℂ} (hs : ‖s‖ < R / 4) :
    ‖logDeriv g s - logDeriv g 0‖ ≤ 64 * M * ‖s‖ / R ^ 2 := by
  obtain ⟨h, hh, eq⟩ := exists_log hg ne
  have zero_mem : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have small (z : ℂ) (hz : ‖z‖ ≤ R / 2) : ‖h z - h 0‖ ≤ 2 * M := by
    refine (borelCaratheodory_zero (f := fun z => h z - h 0) hM (hh.sub_const _) (fun w hw => ?_) hR
      (mem_ball_zero_iff.2 (by linarith)) (sub_self _)).trans ?_
    · have := le w hw
      rw [← eq hw, ← eq zero_mem] at this
      simpa [norm_exp, ← Real.exp_add] using this
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
  have slope (z : ℂ) (hz : ‖z‖ < R / 4) : ‖deriv h z‖ ≤ 2 * M / (R / 4) := by
    rw [← deriv_sub_const (h 0)]
    have near (w) (hw : w ∈ closedBall z (R / 4)) : ‖w‖ ≤ R / 2 := by
      linarith [norm_le_of_mem_closedBall hw]
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ((hh.sub_const _).diffContOnCl_ball fun w hw => mem_ball_zero_iff.2 (by linarith [near w hw]))
      fun w hw => small w (near w (sphere_subset_closedBall hw))
  have deriv_eq (z) (hz : z ∈ ball 0 R) : logDeriv g z = deriv h z := by
    have nhd := isOpen_ball.mem_nhds hz
    have := (hh.differentiableAt nhd).hasDerivAt.cexp.congr_of_eventuallyEq
      (eq.symm.eventuallyEq_of_mem nhd)
    rw [logDeriv_apply, this.deriv, ← eq hz]
    simp
  have schwarz := dist_le_div_mul_dist_of_mapsTo_ball (f := deriv h) (c := 0) (R₁ := R / 4)
    (R₂ := 2 * M / (R / 4) + 2 * M / (R / 4))
    ((hh.deriv isOpen_ball).mono (ball_subset_ball (by linarith)))
    (fun z hz => mem_closedBall_iff_norm.2 <|
      norm_sub_le_of_le (slope z (mem_ball_zero_iff.1 hz)) (slope 0 (by simpa)))
    (mem_ball_zero_iff.2 hs)
  rw [deriv_eq s (mem_ball_zero_iff.2 (by linarith)), deriv_eq 0 zero_mem, ← dist_eq_norm]
  refine schwarz.trans_eq ?_
  rw [dist_zero_right]
  field

namespace IsOrderOne

variable {f : ℂ → ℂ} (hf : IsOrderOne f)
include hf

theorem order_ne_top (z : ℂ) : analyticOrderAt f z ≠ ⊤ := fun h =>
  hf.ne_zero <| AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun z _ => hf.differentiable.analyticAt z) isPreconnected_univ (mem_univ z)
    (analyticOrderAt_eq_top.1 h) (mem_univ 0)

theorem finite_zeros (R : ℝ) : {z | ‖z‖ ≤ R ∧ f z = 0}.Finite := by
  by_contra infinite
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact infinite
    (isCompact_closedBall (0 : ℂ) R) fun z hz => mem_closedBall_zero_iff.2 hz.1
  refine hf.order_ne_top z (analyticOrderAt_eq_top.2 ?_)
  exact (hf.differentiable.analyticAt z).frequently_zero_iff_eventually_zero.1
    ((accPt_iff_frequently_nhdsNE.1 hz).mono fun _ h => h.2)

noncomputable def zerosIn (R : ℝ) : Finset ℂ := (hf.finite_zeros R).toFinset

@[simp] theorem mem_zerosIn {R : ℝ} {z : ℂ} : z ∈ hf.zerosIn R ↔ ‖z‖ ≤ R ∧ f z = 0 :=
  Set.Finite.mem_toFinset _

theorem countable_zeros : {z | f z = 0}.Countable :=
  (countable_iUnion fun n : ℕ => (hf.finite_zeros n).countable).mono fun z hz => by
    exact mem_iUnion.2 ⟨⌈‖z‖⌉₊, Nat.le_ceil _, hz⟩

theorem exists_factor (S : Finset ℂ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z ∈ S, g z ≠ 0) ∧
    ∀ z, f z = (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by
  let P (S : Finset ℂ) (z : ℂ) := ∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt f ρ
  have hP (S) : Differentiable ℂ (P S) := by fun_prop
  have P_ne {S z} (hz : z ∉ S) : P S z ≠ 0 := Finset.prod_ne_zero_iff.2 fun ρ hρ =>
    pow_ne_zero _ (sub_ne_zero.2 fun h => hz (h ▸ hρ))
  have near (w : ℂ) : ∃ u : ℂ → ℂ, DifferentiableAt ℂ u w ∧ (w ∈ S → u w ≠ 0) ∧
      ∀ᶠ z in 𝓝 w, f z = P S z * u z := by
    by_cases hw : w ∈ S
    · obtain ⟨v, hv, ne, eq⟩ :=
        ((hf.differentiable.analyticAt w).analyticOrderNatAt_eq_iff (hf.order_ne_top w)).1 rfl
      have rest := P_ne (Finset.notMem_erase w S)
      refine ⟨v / P (S.erase w), hv.differentiableAt.div (hP _ w) rest,
        fun _ => div_ne_zero ne rest, ?_⟩
      filter_upwards [eq, (hP _ w).continuousAt.eventually_ne rest] with z eq ne
      have : P S z = (z - w) ^ analyticOrderNatAt f w * P (S.erase w) z :=
        (Finset.mul_prod_erase S _ hw).symm
      rw [eq, this, smul_eq_mul, Pi.div_apply]
      field
    · refine ⟨f / P S, (hf.differentiable w).div (hP _ w) (P_ne hw), fun h => absurd h hw, ?_⟩
      filter_upwards [(hP _ w).continuousAt.eventually_ne (P_ne hw)] with z ne
      rw [Pi.div_apply, mul_div_cancel₀ _ ne]
  choose u hu ne eq using near
  refine ⟨fun z => u z z, fun w => (hu w).congr_of_eventuallyEq ?_, ne, fun z => (eq z).self_of_nhds⟩
  filter_upwards [eq w, (S.erase w).finite_toSet.isClosed.compl_mem_nhds (x := w) (by simp)]
    with z hz out
  obtain rfl | other := eq_or_ne z w
  · rfl
  exact mul_left_cancel₀ (P_ne fun h => out (Finset.mem_erase.2 ⟨other, h⟩))
    ((eq z).self_of_nhds.symm.trans hz)

theorem landau {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (le : ∀ z, ‖z‖ ≤ 3 * R → ‖f z‖ ≤ Real.exp M * ‖f 0‖) :
    ∑ ρ ∈ hf.zerosIn R, (analyticOrderNatAt f ρ : ℝ) ≤ 2 * M ∧
    ∀ s, ‖s‖ < R / 4 → f s ≠ 0 → ‖logDeriv f s - logDeriv f 0 - ∑ ρ ∈ hf.zerosIn R,
      analyticOrderNatAt f ρ * ((s - ρ)⁻¹ - (0 - ρ)⁻¹)‖ ≤ 64 * M * ‖s‖ / R ^ 2 := by
  obtain ⟨g, hg, ne, eq⟩ := hf.exists_factor (hf.zerosIn R)
  set m := analyticOrderNatAt f
  let P (z : ℂ) := ∏ ρ ∈ hf.zerosIn R, (z - ρ) ^ m ρ
  replace eq : ∀ z, f z = P z * g z := eq
  obtain ⟨P0, g0⟩ := mul_ne_zero_iff.1 (eq 0 ▸ hf.ne_zero)
  set N := ∑ ρ ∈ hf.zerosIn R, m ρ with hN
  have bound (z : ℂ) (hz : ‖z‖ ≤ 3 * R) : ‖g z‖ ≤ Real.exp M * ‖g 0‖ / 2 ^ N := by
    have pos : 3 * R ≠ 0 := by positivity
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (3 * R)) isBounded_ball
      hg.diffContOnCl (fun w hw => ?_) (by simpa [closure_ball _ pos])
    rw [frontier_ball _ pos, mem_sphere_zero_iff_norm] at hw
    have large : 2 ^ N * ‖P 0‖ ≤ ‖P w‖ := by
      simp only [P, N, norm_prod, norm_pow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
        ← mul_pow]
      gcongr with ρ hρ
      rw [zero_sub, norm_neg]
      linarith [(hf.mem_zerosIn.1 hρ).1, norm_sub_norm_le w ρ]
    have := le w hw.le
    rw [eq, eq, norm_mul, norm_mul] at this
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 P0)
    nlinarith [norm_nonneg (g w)]
  constructor
  · have := bound 0 (by simpa using hR.le)
    rw [le_div_iff₀' (by positivity)] at this
    have := Real.log_le_log (by positivity) (le_of_mul_le_mul_right this (norm_pos_iff.2 g0))
    rw [Real.log_pow, Real.log_exp] at this
    rw [← Nat.cast_sum, ← hN]
    nlinarith [Real.log_two_gt_d9, N.cast_nonneg (α := ℝ)]
  intro s hs fs
  have split (z : ℂ) (hz : f z ≠ 0) :
      logDeriv f z = ∑ ρ ∈ hf.zerosIn R, m ρ * (z - ρ)⁻¹ + logDeriv g z := by
    obtain ⟨Pz, gz⟩ := mul_ne_zero_iff.1 (eq z ▸ hz)
    have : logDeriv f z = logDeriv (fun z => P z * g z) z := by rw [← funext eq]
    rw [this, CompatibilityTheory.logDeriv_mul z Pz gz (by fun_prop) (hg z)]
    congr 1
    refine (CompatibilityTheory.logDeriv_prod (f := fun ρ z => (z - ρ) ^ m ρ) (Finset.prod_ne_zero_iff.1 Pz)
      (by fun_prop)).trans (Finset.sum_congr rfl fun ρ _ => ?_)
    rw [logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv_apply]
  have key := norm_logDeriv_sub_le hR hM hg.differentiableOn
    (fun z hz zero => ne z (hf.mem_zerosIn.2 ⟨(mem_ball_zero_iff.1 hz).le, by simp [eq, zero]⟩) zero)
    (fun z hz => (bound z (by linarith [mem_ball_zero_iff.1 hz])).trans
      (div_le_self (by positivity) (one_le_pow₀ one_le_two))) hs
  convert key using 2
  simp only [split s fs, split 0 hf.ne_zero, mul_sub, Finset.sum_sub_distrib]
  ring

theorem exists_growth {a : ℝ} (ha : 1 < a) : ∃ C > 0, ∀ R : ℝ, 1 ≤ R → ∀ z, ‖z‖ ≤ 3 * R →
    ‖f z‖ ≤ Real.exp (C * R ^ a) * ‖f 0‖ := by
  obtain ⟨C, hC⟩ := hf.growth a ha
  refine ⟨|C * 3 ^ a| + |Real.log ‖f 0‖| + 1, by positivity, fun R hR z hz => ?_⟩
  refine (hC (3 * R) (by linarith) z hz).trans ?_
  nth_rw 2 [← Real.exp_log (norm_pos_iff.2 hf.ne_zero)]
  rw [← Real.exp_add, Real.exp_le_exp, Real.mul_rpow (by norm_num) (by linarith)]
  have : 1 ≤ R ^ a := Real.one_le_rpow hR (by linarith)
  nlinarith [le_abs_self (C * 3 ^ a), neg_abs_le (Real.log ‖f 0‖), abs_nonneg (Real.log ‖f 0‖)]

theorem summable {a : ℝ} (ha : 1 < a) :
    Summable fun ρ : ℂ => analyticOrderNatAt f ρ * (1 + ‖ρ‖) ^ (-a) := by
  obtain ⟨b, hb, hba⟩ := exists_between ha
  obtain ⟨C, pos, hC⟩ := hf.exists_growth hb
  have shell (ρ : ℂ) := exists_nat_pow_near (x := 1 + ‖ρ‖) (by simp) one_lt_two
  choose k low high using shell
  have geometric : Summable fun n : ℕ => 2 * C * 2 ^ b * ((2 : ℝ) ^ (b - a)) ^ n :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_left _
  refine summable_of_sum_le (c := ∑' n : ℕ, 2 * C * 2 ^ b * ((2 : ℝ) ^ (b - a)) ^ n)
    (fun ρ => by positivity) fun S => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) fun _ => Finset.mem_image_of_mem k]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_)
    (geometric.sum_le_tsum (S.image k) fun _ _ => by positivity)
  have count := (hf.landau (R := 2 ^ (n + 1)) (by positivity) (by positivity)
    (hC _ (one_le_pow₀ one_le_two))).1
  have part : ∑ ρ ∈ S with k ρ = n, (analyticOrderNatAt f ρ : ℝ) ≤
      ∑ ρ ∈ hf.zerosIn (2 ^ (n + 1)), (analyticOrderNatAt f ρ : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_le]
    refine Finset.sum_le_sum_of_ne_zero fun ρ hρ ne => hf.mem_zerosIn.2
      ⟨?_, apply_eq_zero_of_analyticOrderNatAt_ne_zero ne⟩
    obtain rfl := (Finset.mem_filter.1 hρ).2
    linarith [high ρ]
  calc _ ≤ ∑ ρ ∈ S with k ρ = n, (analyticOrderNatAt f ρ : ℝ) * ((2 : ℝ) ^ n) ^ (-a) := by
        refine Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        obtain rfl := (Finset.mem_filter.1 hρ).2
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (low ρ) (by linarith)
    _ ≤ 2 * (C * ((2 : ℝ) ^ (n + 1)) ^ b) * ((2 : ℝ) ^ n) ^ (-a) := by
        grw [← Finset.sum_mul, part, count]
    _ = _ := by
        rw [← Real.rpow_pow_comm zero_le_two, ← Real.rpow_pow_comm zero_le_two, sub_eq_add_neg,
          Real.rpow_add two_pos]
        ring

theorem hasSum_logDeriv_sub_zero {s : ℂ} (hs : f s ≠ 0) :
    HasSum (fun ρ : ℂ => analyticOrderNatAt f ρ * ((s - ρ)⁻¹ - (0 - ρ)⁻¹))
      (logDeriv f s - logDeriv f 0) := by
  set T := fun ρ : ℂ => analyticOrderNatAt f ρ * ((s - ρ)⁻¹ - (0 - ρ)⁻¹)
  have vanish {ρ} (h : f ρ ≠ 0) : T ρ = 0 := by
    simp [T, not_not.1 (mt apply_eq_zero_of_analyticOrderNatAt_ne_zero h)]
  have summable : Summable T := by
    refine ((hf.summable one_lt_two).mul_left (4 * ‖s‖)).of_norm_bounded_eventually ?_
    filter_upwards [(hf.finite_zeros (2 * ‖s‖ + 1)).compl_mem_cofinite] with ρ hρ
    by_cases zero : f ρ = 0
    swap
    · rw [vanish zero, norm_zero]
      positivity
    have large : 2 * ‖s‖ + 1 < ‖ρ‖ := not_le.1 fun h => hρ ⟨h, zero⟩
    have h₁ : (1 + ‖ρ‖) / 2 ≤ ‖s - ρ‖ := by linarith [norm_sub_norm_le ρ s, norm_sub_rev ρ s]
    have h₂ : (1 + ‖ρ‖) / 2 ≤ ‖0 - ρ‖ := by
      rw [zero_sub, norm_neg]
      linarith [norm_nonneg s]
    have pos : 0 < (1 + ‖ρ‖) / 2 := by positivity
    simp only [T]
    rw [inv_sub_inv (norm_pos_iff.1 (pos.trans_le h₁)) (norm_pos_iff.1 (pos.trans_le h₂)), norm_mul,
      norm_div, norm_mul, show 0 - ρ - (s - ρ) = -s by ring, norm_neg, norm_natCast,
      Real.rpow_neg (by positivity), Real.rpow_two]
    calc _ ≤ analyticOrderNatAt f ρ * (‖s‖ / ((1 + ‖ρ‖) / 2 * ((1 + ‖ρ‖) / 2))) := by gcongr
      _ = _ := by field
  have limit : Tendsto (fun R : ℝ => ∑ ρ ∈ hf.zerosIn R, T ρ) atTop (𝓝 (∑' ρ, T ρ)) := by
    simp only [sum_eq_tsum_indicator (L := .unconditional ℂ)]
    refine tendsto_tsum_of_dominated_convergence summable.norm (fun ρ => ?_)
      (.of_forall fun R ρ => norm_indicator_le_norm_self ..)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop ‖ρ‖).mono fun R hR => ?_)
    exact (indicator_apply_eq_self.2 fun out => vanish fun h => out (hf.mem_zerosIn.2 ⟨hR, h⟩)).symm
  refine summable.hasSum_iff.2 (tendsto_nhds_unique limit ?_)
  obtain ⟨C, pos, hC⟩ := hf.exists_growth (a := 3 / 2) (by norm_num)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (y := 1 / 2) one_half_pos).const_mul (64 * C * ‖s‖))
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (4 * ‖s‖)] with R hR large
  rw [norm_sub_rev]
  refine ((hf.landau (by positivity) (by positivity) (hC R hR)).2 s (by linarith) hs).trans_eq ?_
  rw [show -(1 / 2 : ℝ) = 3 / 2 - 2 by norm_num, Real.rpow_sub (by positivity), Real.rpow_two]
  ring

theorem hasSum_logDeriv_sub {s w : ℂ} (hs : f s ≠ 0) (hw : f w ≠ 0) :
    HasSum (fun ρ : ℂ => analyticOrderNatAt f ρ * ((s - ρ)⁻¹ - (w - ρ)⁻¹))
      (logDeriv f s - logDeriv f w) := by
  simpa only [← mul_sub, sub_sub_sub_cancel_right] using
    (hf.hasSum_logDeriv_sub_zero hs).sub (hf.hasSum_logDeriv_sub_zero hw)

end IsOrderOne

end FontaineMazurTheory.Weil.Zeta
