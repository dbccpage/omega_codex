import Gln.GaussianModel.Foundations.Zeros.EulerProduct.IntegratedFormula

noncomputable section
namespace AutomorphicGLn.Input
open Complex ComplexConjugate Filter Topology Set MeasureTheory GaussianFoundations.Zeros.LFun

theorem abs_cos_mul_cos_lt {x : ℝ} (hx : x ≠ 0) : |Real.cos x * Real.cos (√2 * x)| < 1 := by
  by_contra! h
  rw [abs_mul] at h
  have h1 := Real.abs_cos_le_one x
  have h2 := Real.abs_cos_le_one (√2 * x)
  obtain ⟨a, ha⟩ := Real.abs_cos_eq_one_iff.1 (h1.antisymm (by nlinarith [abs_nonneg (Real.cos x)]))
  obtain ⟨b, hb⟩ := Real.abs_cos_eq_one_iff.1 (h2.antisymm (by nlinarith [abs_nonneg (Real.cos (√2 * x))]))
  subst ha
  refine (irrational_sqrt_two.mul_intCast (m := a) (by simpa using hx)).ne_int b ?_
  exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)

theorem mass_eq_zero {c : ℕ → ℂ} {x : ℕ → ℝ} {f : ℝ → ℂ} (hc : Summable c) (hf : IntegrableOn f (Ioi 0))
    (h : ∀ t : ℝ, ∑' k, c k * exp ((t * x k : ℝ) * I) + ∫ ξ in Ioi 0, f ξ * exp ((t * ξ : ℝ) * I) = 0)
    {q : ℕ} (hx : ∀ k, x k = x q → k = q) : c q = 0 := by
  let Φ (g : ℝ → ℂ) := ∑' k, c k * g (x k) + ∫ ξ in Ioi 0, f ξ * g ξ
  let P (g : ℝ → ℂ) := Continuous g ∧ (∀ ξ, ‖g ξ‖ ≤ 1) ∧ ∀ t : ℝ, Φ (fun ξ => g ξ * exp ((t * ξ : ℝ) * I)) = 0
  have le (z : ℂ) {w : ℂ} (h : ‖w‖ ≤ 1) : ‖z * w‖ ≤ ‖z‖ := (norm_mul_le_of_le le_rfl h).trans_eq (mul_one _)
  have step (a : ℝ) {g} (hg : P g) : P fun ξ => g ξ * Real.cos (a * (ξ - x q)) := by
    obtain ⟨g1, g2, g3⟩ := hg
    refine ⟨by fun_prop, fun ξ => (le _ ((norm_real _).trans_le (Real.abs_cos_le_one _))).trans (g2 ξ), fun t => ?_⟩
    have b (t ξ : ℝ) : ‖g ξ * exp ((t * ξ : ℝ) * I)‖ ≤ 1 := (le _ (norm_exp_ofReal_mul_I _).le).trans (g2 ξ)
    have S (t : ℝ) := (hc.norm.of_norm_bounded fun k => le (c k) (b t (x k))).mul_left
    have J (t : ℝ) := (hf.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall (b t))).const_mul
    have e (z : ℂ) (ξ : ℝ) : z * (g ξ * Real.cos (a * (ξ - x q)) * exp ((t * ξ : ℝ) * I)) =
        exp (-a * x q * I) / 2 * (z * (g ξ * exp (((t + a) * ξ : ℝ) * I))) +
        exp (a * x q * I) / 2 * (z * (g ξ * exp (((t - a) * ξ : ℝ) * I))) := by
      push_cast
      simp only [cos, sub_eq_add_neg, mul_add, add_mul, neg_mul, mul_neg, neg_add, neg_neg, exp_add]; ring
    have u := g3 (t + a)
    have v := g3 (t - a)
    simp only [Φ, e] at u v ⊢
    rw [(S _ _).tsum_add (S _ _), integral_add (J _ _) (J _ _), tsum_mul_left, tsum_mul_left, integral_const_mul,
      integral_const_mul]
    linear_combination exp (-a * x q * I) / 2 * u + exp (a * x q * I) / 2 * v
  let w (ξ : ℝ) : ℂ := (Real.cos (ξ - x q) * Real.cos (√2 * (ξ - x q)) : ℝ)
  have hP (n : ℕ) : P fun ξ => w ξ ^ n := by
    induction n with
    | zero => exact ⟨continuous_const, by simp, by simpa [Φ] using h⟩
    | succ n ih => simpa only [w, one_mul, pow_succ, ofReal_mul, mul_assoc] using step √2 (step 1 ih)
  have lim (z : ℂ) {ξ : ℝ} (h : ξ ≠ x q) : Tendsto (fun n : ℕ => z * w ξ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      ((norm_real _).trans_lt (abs_cos_mul_cos_lt (sub_ne_zero.2 h)))).const_mul z
  have S := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun k => if k = q then c q else 0) hc.norm
    (fun k => by
      split_ifs with e
      exacts [by simp [e, w], lim _ (mt (hx k) e)]) (.of_forall fun n k => le (c k) ((hP n).2.1 (x k)))
  have J := tendsto_integral_of_dominated_convergence (F := fun n ξ => f ξ * w ξ ^ n) _
    (fun n => hf.1.mul (hP n).1.aestronglyMeasurable) hf.norm (fun n => .of_forall fun ξ => le _ ((hP n).2.1 ξ))
    ((Measure.ae_ne _ (x q)).mono fun ξ => lim _)
  have z (n : ℕ) := (hP n).2.2 0
  simp only [Φ, zero_mul, ofReal_zero, exp_zero, mul_one] at z
  simpa [z, eq_comm] using S.add J

def mirror (F : ℂ → ℂ) (s : ℂ) : ℂ := conj (F (1 - conj s))

variable {F G G' : ℂ → ℂ} {s z : ℂ}

theorem deriv_mirror : deriv (mirror F) s = -mirror (deriv F) s := by
  refine (congrFun (deriv_conj_conj (f := fun s => F (1 - s))) s).trans ?_
  simp [deriv_comp_const_sub, mirror]

theorem analyticOnNhd_mirror (h : AnalyticOnNhd ℂ F {s | 0 < s.re}) : AnalyticOnNhd ℂ (mirror F) {s | s.re < 1} :=
  DifferentiableOn.analyticOnNhd (fun s hs => ((differentiableAt_conj_conj_iff (f := fun s => F (1 - s))).2
    ((h (1 - conj s) (by simpa using hs)).differentiableAt.comp _ (by fun_prop))).differentiableWithinAt)
    (isOpen_lt continuous_re continuous_const)

theorem eq_zero_of_mirror {C : ℝ} (hF : AnalyticOnNhd ℂ F {s | 0 < s.re}) (hb : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖F s‖ ≤ C)
    (hl : Tendsto (fun x : ℝ => F x) atTop (𝓝 0)) (symm : F =ᶠ[𝓝 (1 / 2)] mirror F) (hs : 0 < s.re) : F s = 0 := by
  have hF' := analyticOnNhd_mirror hF
  have e := (hF.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq (hF'.mono inter_subset_right)
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected (by norm_num) symm
  let E (s : ℂ) := if 0 < s.re then F s else mirror F s
  have r (s : ℂ) (hs : 0 < s.re) : E s = F s := ite_eq_left hs
  have l (s : ℂ) (hs : s.re < 1) : E s = mirror F s := ite_eq_right_iff.2 fun h => e ⟨h, hs⟩
  have hE : Differentiable ℂ E := fun s => by
    rcases (by grind : 0 < s.re ∨ s.re < 1) with h | h
    · exact (hF s h).differentiableAt.congr_of_eventuallyEq (((continuous_re.tendsto s).eventually_const_lt h).mono r)
    · exact (hF' s h).differentiableAt.congr_of_eventuallyEq (((continuous_re.tendsto s).eventually_lt_const h).mono l)
  have const := hE.apply_eq_apply_of_bounded <| isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_range.2 fun s => by
    rcases le_total (1 / 2) s.re with h | h
    · exact r s (by linarith) ▸ hb s h
    · rw [l s (by linarith), mirror, norm_conj]; exact hb _ (by rw [sub_re, one_re, conj_re]; linarith)⟩
  exact tendsto_nhds_unique (tendsto_nhds_of_eventually_eq ((eventually_gt_atTop 0).mono fun (x : ℝ) hx => by
    rw [← r x hx, const x s, r s hs])) hl

theorem germ_eq (hF : MeromorphicOn F {s | 0 < s.re}) (hG : Meromorphic G) (h : ∀ s : ℂ, 2 < s.re → G s = F s)
    (hz : 0 < z.re) : G =ᶠ[𝓝[≠] z] F :=
  (meromorphicOrderAt_eq_top_iff.1 <| (hG.meromorphicOn.sub hF).meromorphicOrderAt_eq_top_of_isPreconnected (x := 3)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) hz <| meromorphicOrderAt_eq_top_iff.2 <| nhdsWithin_le_nhds <|
    eventually_of_mem ((isOpen_re 2).mem_nhds (by norm_num)) fun s hs => sub_eq_zero.2 (h s hs)).mono fun _ => sub_eq_zero.1

structure Skew (G : ℂ → ℂ) : Prop where
  meromorphic : Meromorphic G
  symm : G =ᶠ[𝓝[≠] (1 / 2)] -mirror G

theorem Skew.sub (h : Skew G) (h' : Skew G') : Skew (G - G') :=
  ⟨h.1.sub h'.1, (h.2.sub h'.2).trans (.of_forall fun s => by simp [mirror]; ring)⟩

theorem tendsto_reflect : Tendsto (fun s : ℂ => 1 - conj s) (𝓝[≠] (1 / 2)) (𝓝[≠] (1 / 2)) := by
  have e : 1 - conj (1 / 2 : ℂ) = 1 / 2 := by norm_num [map_ofNat]
  conv_rhs => rw [← e]
  exact (Continuous.continuousWithinAt (f := fun s : ℂ => 1 - conj s) (by fun_prop)).tendsto_nhdsWithin
    fun s hs h => hs (star_injective (sub_right_injective h))

theorem Skew.rigid (hG : Skew G) {a : ℝ → ℂ} {b : ℕ → ℂ} {d : ℝ} {B : ℂ} (am : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d)
    (hb : LSeries.abscissaOfAbsConv b ≤ (0 : ℝ)) (h : ∀ s : ℂ, 2 < s.re → G s = arch k1 a s - LSeries b s + B) :
    (∀ q > 1, b q = 0) ∧ ∃ C : ℂ, C.re = 0 ∧ ∀ s : ℂ, 2 < s.re → G s = C := by
  let F (s : ℂ) := arch k1 a s - LSeries b s + B
  have lt {s : ℂ} (hs : 0 < s.re) : LSeries.abscissaOfAbsConv b < s.re := hb.trans_lt (mod_cast hs)
  have hd {s : ℂ} (hs : 0 < s.re) : HasDerivAt F (LSeries (LSeries.logMul b) s + arch k2 a s) s :=
    (((hasDerivAt_archimedean_k1 am ha hs).fun_sub (LSeries_hasDerivAt (lt hs))).add_const B).congr_deriv (by ring)
  have hF : AnalyticOnNhd ℂ F {s | 0 < s.re} :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hd hs).differentiableAt.differentiableWithinAt) (isOpen_re 0)
  have e := germ_eq hF.meromorphicOn hG.1 h (z := 1 / 2) (by simp)
  have symm : F =ᶠ[𝓝 (1 / 2)] -mirror F := by
    refine ((hF _ (by simp)).frequently_eq_iff_eventually_eq (analyticOnNhd_mirror hF _ (by norm_num)).neg).1
      (Eventually.frequently ?_)
    filter_upwards [e, hG.2, tendsto_reflect.eventually e] with s h1 h2 h3
    simpa only [Pi.neg_apply, mirror, h1, h3] using h2
  have zero {s : ℂ} (hs : 0 < s.re) : deriv F s = 0 := by
    have S := (LSeriesSummable_logMul_of_lt_re (lt (s := 1 / 2) (by simp))).norm.hasSum
    have J := (dom_k2.integrable_mul am ha (s := 1 / 2) (by simp)).norm
    refine eq_zero_of_mirror hF.deriv (fun s hs => (congrArg _ (hd (by linarith)).deriv).trans_le (norm_add_le_of_le
      (tsum_of_norm_bounded S (LSeries.norm_term_le_of_re_le_re _ (by simpa using hs)))
      (norm_integral_le_of_norm_le J (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ (hξ : 0 < ξ) => ?_)))) ?_ ?_ hs
    · simp only [k2, norm_mul, norm_div, norm_exp]; gcongr _ * (_ * Real.exp ?_ / _); simpa [hξ] using hs
    · have l1 := LSeries.tendsto_atTop (f := LSeries.logMul b) (by simpa using hb.trans_lt (EReal.coe_lt_top _))
      have l2 : Tendsto (fun x : ℝ => arch k2 a x) atTop (𝓝 0) := squeeze_zero_norm'
        ((eventually_gt_atTop 1).mono fun (x : ℝ) hx => norm_archimedean_k2_le (s := x) ha hx)
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1) tendsto_id))
      refine .congr' ((eventually_gt_atTop 0).mono fun (x : ℝ) hx => (hd (s := x) hx).deriv.symm) ?_
      simpa [LSeries.logMul] using l1.add l2
    · exact symm.deriv.trans (.of_forall fun s => by simp [deriv_mirror])
  refine ⟨fun q hq => ?_, F (1 / 2), ?_, fun s hs => (h s hs).trans <| (isOpen_re 0).is_const_of_deriv_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected hF.differentiableOn (fun _ => zero) (two_pos.trans hs) (by simp)⟩
  · have hl := Real.log_pos (x := q) (mod_cast hq)
    have := mass_eq_zero (x := fun k => Real.log k) (q := q) (LSeriesSummable_logMul_of_lt_re (lt (s := 1) (by simp)))
      (dom_k2.integrable_mul am ha (s := 1) (by simp)) (fun t => ?_) fun k hk => ?_
    · rw [LSeries.term_of_ne_zero (by omega), LSeries.logMul, ← natCast_log, cpow_one] at this
      simpa only [div_eq_zero_iff, mul_eq_zero, ofReal_eq_zero, hl.ne', Nat.cast_eq_zero, show q ≠ 0 by omega,
        false_or, or_false] using this
    · rw [← zero (s := 1 - t * I) (by simp), (hd (by simp)).deriv]
      refine congrArg₂ _ (tsum_congr fun k => ?_) (congrArg _ (funext fun ξ => ?_))
      · rcases eq_or_ne k 0 with rfl | hk
        · simp
        simp only [LSeries.term_of_ne_zero hk, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hk), div_eq_mul_inv, ← exp_neg,
          mul_assoc (LSeries.logMul b k), ← exp_add]
        push_cast; ring_nf
      · simp only [k2, show -(1 - t * I) * ξ = -1 * ξ + (t * ξ : ℝ) * I by push_cast; ring, exp_add]; ring
    · rcases k.eq_zero_or_pos with rfl | h0
      · simp [← hk] at hl
      · exact Nat.cast_injective (Real.log_injOn_pos (by simpa) (by simp; omega) hk)
  · have := congrArg re symm.self_of_nhds
    norm_num [mirror, map_ofNat] at this
    linarith

end AutomorphicGLn.Input
