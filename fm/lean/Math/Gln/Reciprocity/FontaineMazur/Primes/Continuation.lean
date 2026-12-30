import Gln.Reciprocity.FontaineMazur.Primes.Contour
import Gln.ForMathlib.LFunction.PrimeError

noncomputable section

open Complex Set Filter Topology Mellin LSeries MeasureTheory
open scoped Real

namespace FontaineMazurTheory.Primes

def strip : Set ℂ := re ⁻¹' Ioo (11 / 20) (3 / 2)

theorem isOpen_strip : IsOpen strip := isOpen_Ioo.preimage continuous_re

theorem mem_strip {s : ℂ} (hs : s.re ∈ Icc (3 / 5) (7 / 5)) : s ∈ strip :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

structure BoundedOnStrip (F : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ F strip
  bounded : ∃ C, ∀ s ∈ strip, ‖F s‖ ≤ C

namespace BoundedOnStrip

variable {F G : ℂ → ℂ}

theorem const (c : ℂ) : BoundedOnStrip fun _ => c := ⟨by fun_prop, _, fun _ _ => le_rfl⟩

theorem add : BoundedOnStrip F → BoundedOnStrip G → BoundedOnStrip fun s => F s + G s
  | ⟨hF, _, hA⟩, ⟨hG, _, hB⟩ => ⟨hF.add hG, _, fun s hs => norm_add_le_of_le (hA s hs) (hB s hs)⟩

theorem mul : BoundedOnStrip F → BoundedOnStrip G → BoundedOnStrip fun s => F s * G s
  | ⟨hF, _, hA⟩, ⟨hG, _, hB⟩ => ⟨hF.mul hG, _, fun s hs => norm_mul_le_of_le (hA s hs) (hB s hs)⟩

theorem inv : BoundedOnStrip fun s => s⁻¹ :=
  ⟨differentiableOn_inv.mono fun _ hs => ne_zero_of_re_pos (lt_trans (by norm_num) hs.1),
    (11 / 20)⁻¹, fun s hs => norm_inv s ▸ inv_anti₀ (by norm_num) (hs.1.le.trans (re_le_norm s))⟩

theorem slope_one (h : BoundedOnStrip F) (hF : Differentiable ℂ F) : BoundedOnStrip (dslope F 1) := by
  have diff := (differentiableOn_dslope (c := 1) univ_mem).2 hF.differentiableOn
  obtain ⟨A, hA⟩ := (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn
    (diff.continuousOn.mono (subset_univ _))
  obtain ⟨B, hB⟩ := h.bounded
  refine ⟨diff.mono (subset_univ _), max A (B + ‖F 1‖), fun s hs => ?_⟩
  obtain near | far := le_total ‖s - 1‖ 1
  · exact le_max_of_le_left (hA s (mem_closedBall_iff_norm.2 near))
  · refine le_max_of_le_right ?_
    grw [← hB s hs, ← norm_sub_le, ← sub_smul_dslope F, norm_smul, ← far, one_mul]

theorem weight (q : ℝ) : BoundedOnStrip (autocorrelationTransform q) := by
  have window (q : ℝ) {z : ℂ} (hz : z.re ≤ 3) :
      ‖windowTransform q z‖ ≤ ∫ x in Ioc 0 (Real.log q), Real.exp (3 * x) :=
    norm_integral_le_of_norm_le (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        simpa [norm_exp] using mul_le_mul_of_nonneg_right hz hx.1.le)
  obtain ⟨C, hC⟩ : ∃ C, ∀ z : ℂ, z.re ≤ 2 → ‖trapezoidTransform q z‖ ≤ C :=
    ⟨_, fun z hz => norm_mul_le_of_le le_rfl (norm_mul_le_of_le (window q (by linarith))
      (window (9 / 8) (by rw [add_re, one_re]; linarith)))⟩
  exact ⟨(differentiable_autocorrelationTransform q).differentiableOn, C * C, fun s hs =>
    norm_mul_le_of_le (hC s (by linarith [hs.2])) (hC _ (by rw [sub_re, one_re]; linarith [hs.1]))⟩

theorem of_tempered {E : ℝ → ℂ} (h : HasTemperedLaplace E (1 / 2)) : BoundedOnStrip (laplace E) := by
  refine ⟨h.analyticOnNhd.differentiableOn.mono fun s hs => lt_trans (by norm_num) hs.1, ?_⟩
  obtain ⟨A, hA⟩ := h
  refine ⟨|A| / (1 / 20) ^ 2, fun s hs => ?_⟩
  refine ((hA s (by linarith [hs.1])).2 (by linarith [hs.2])).trans ?_
  gcongr
  · exact le_abs_self A
  · linarith [hs.1]

theorem series {d : ℕ → ℂ} (hd : d =O[⊤] ⇑ArithmeticFunction.vonMangoldt)
    (zero : ∀ᶠ p in atTop, p.Prime → d p = 0) : BoundedOnStrip (LSeries d) := by
  obtain ⟨C, hC, le⟩ := hd.exists_pos
  let e (n : ℕ) : ℝ := C * if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0
  have powers : LSeriesSummable (fun n => e n) (11 / 20) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1 / 2) ?_
      (fun n => by have := @ArithmeticFunction.vonMangoldt_nonneg n; positivity) (by norm_num) (by norm_num)
    refine ((Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left C).congr (fun n => ?_) fun n => Real.sqrt_eq_rpow _
    simp only [Function.comp, Pi.sub_apply, Chebyshev.psi_sub_theta_eq_sum_not_prime,
      Nat.floor_natCast, Finset.sum_filter, Finset.mul_sum, e]
    rfl
  have summable : LSeriesSummable d (11 / 20) := by
    refine (Summable.norm powers).of_norm_bounded_eventually_nat (zero.mono fun n hn => norm_term_le _ ?_)
    by_cases prime : n.Prime
    · simp [hn prime]
    · simpa [e, prime, abs_of_pos hC] using eventually_top.1 le.bound n
  have lt {s : ℂ} (hs : s ∈ strip) : (11 / 20 : ℂ).re < s.re := by simpa using hs.1
  exact ⟨(LSeries_differentiableOn d).mono fun s hs =>
    summable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.2 (lt hs)), _, fun s hs =>
    tsum_of_norm_bounded (Summable.norm summable).hasSum (norm_term_le_of_re_le_re d (lt hs).le)⟩

end BoundedOnStrip

def BoundedForWidth (b : ℕ → ℂ) (δ : ℂ) (q : ℝ) : Prop := ∃ F, BoundedOnStrip F ∧
  ∀ s : ℂ, 1 < s.re → F s = autocorrelationTransform q s * (LSeries b s - δ / (s - 1))

variable {b : ℕ → ℂ} {δ : ℂ} {q : ℝ}

theorem boundedForWidth_of_tempered {c : ℕ → ℝ} {Q : ℕ} (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q)
    (hb : b =O[⊤] ⇑ArithmeticFunction.vonMangoldt)
    (hc : (fun n => (c n : ℂ)) =O[⊤] ⇑ArithmeticFunction.vonMangoldt)
    (same : ∀ p, p.Prime → b p = δ * c p)
    (h : HasTemperedLaplace (fun u => δ * (primeError (roughPart Q c) q u * exp (u / 2))) (1 / 2)) :
    BoundedForWidth b δ q := by
  let r (n : ℕ) : ℂ := δ * (roughPart Q c n : ℝ)
  have hr : r =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
    ((Asymptotics.isBigO_of_le _ fun n => by
      simpa only [norm_real] using norm_indicator_le_norm_self c n).trans hc).const_mul_left δ
  have rest : BoundedOnStrip (LSeries (b - r)) := .series (hb.sub hr) <| by
    filter_upwards [eventually_gt_atTop Q] with p large hp
    have : p ∉ (Q + 1).smoothNumbers := fun mem => by
      have := Nat.mem_smoothNumbers'.1 mem p hp dvd_rfl
      omega
    simp [r, same p hp, this]
  set κ := autocorrelationTransform q 1 with hκ
  have weight := BoundedOnStrip.weight q
  refine ⟨_, (((BoundedOnStrip.of_tempered h).add (.mul (.const (δ * κ)) .inv)).add
    (.mul (.const (-δ)) (weight.slope_one (differentiable_autocorrelationTransform q)))).add
    (weight.mul rest), fun s hs => ?_⟩
  have summable := LSeriesSummable_of_isBigO_vonMangoldt hr hs
  obtain ⟨int₁, eq₁⟩ := integral_tsum_mul_autocorrelation hq
    (eq_zero_of_isBigO_vonMangoldt hr not_isPrimePow_zero) summable
  obtain ⟨int₂, eq₂⟩ := laplace_const_mul_exp (ρ := 1) (δ * κ) hs
  obtain ⟨int₃, eq₃⟩ := laplace_const_mul_exp (ρ := 0) (δ * κ) (one_pos.trans hs)
  have vanishes (u : ℝ) (hu : u ≤ 0) (m : ℕ) : r m * autocorrelation q (m / u.exp) = 0 := by
    by_cases smooth : m ∈ (Q + 1).smoothNumbers <;>
      simp [r, smooth, autocorrelation_eq_zero hq hQ (hu.trans (Real.log_nonneg (by linarith)))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    (by simp +contextual [vanishes])] at eq₁
  have eq : laplace (fun u => δ * (primeError (roughPart Q c) q u * exp (u / 2))) s =
      LSeries r s * autocorrelationTransform q s - (δ * κ / (s - 1) + δ * κ / (s - 0)) := by
    rw [← eq₁, ← eq₂, ← eq₃, laplace, laplace, laplace, ← integral_add int₂ int₃,
      ← integral_sub int₁.integrableOn (Integrable.fun_add int₂ int₃)]
    congr with u
    simp only [r, mul_assoc δ, tsum_mul_left, primeError, hκ, autocorrelationTransform_one hq]
    push_cast
    rw [div_mul_cancel₀ _ (exp_ne_zero _), one_mul, zero_mul, exp_zero]
    ring
  simp only [eq, LSeries_sub (LSeriesSummable_of_isBigO_vonMangoldt hb hs) summable,
    dslope_of_ne _ (ne_of_apply_ne re (show s.re ≠ (1 : ℂ).re from hs.ne')), slope_def_field, ← hκ]
  ring

theorem mul_windowTransform (hq : 1 < q) (z : ℂ) :
    z * windowTransform q z = exp (z * Real.log q) - 1 := by
  obtain rfl | ne := eq_or_ne z 0
  · simp
  have pos := one_pos.trans hq
  rw [windowTransform_eq hq ne, mul_div_cancel₀ _ ne, cpow_def_of_ne_zero (mod_cast pos.ne'),
    ofReal_log pos.le, mul_comm]

theorem eq_of_autocorrelationTransform_eq_zero {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) {s : ℂ}
    (hs : s ∈ strip) (h : autocorrelationTransform p s = 0) (h' : autocorrelationTransform p' s = 0) :
    p = p' := by
  have key {q : ℝ} (hq : 1 < q) (h : autocorrelationTransform q s = 0) :
      0 < ‖1 - s‖ ∧ ∃ n : ℕ, ‖1 - s‖ * Real.log q = n * (2 * π) := by
    have zero : windowTransform q (1 - s) = 0 := by
      have := (mul_eq_zero.1 h).resolve_left (trapezoidTransform_ne_zero hq (by linarith [hs.1]))
      simpa [trapezoidTransform, windowTransform_ne_zero (q := 9 / 8) (z := 1 + (1 - s)) (by norm_num)
        (by simp; linarith [hs.2])] using this
    have log_pos := Real.log_pos hq
    refine ⟨norm_pos_iff.2 fun eq => log_pos.ne' ?_, ?_⟩
    · simpa [eq, windowTransform, log_pos.le, -Real.log_eq_zero] using zero
    obtain ⟨n, eq⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 <| by rw [← mul_windowTransform hq (1 - s), zero, mul_zero])
    exact ⟨n.natAbs, by simpa [abs_of_pos log_pos, abs_of_pos Real.pi_pos] using congr(‖$eq‖)⟩
  obtain ⟨pos, n, eq⟩ := key (mod_cast hp.one_lt) h
  obtain ⟨-, n', eq'⟩ := key (mod_cast hp'.one_lt) h'
  have ne : n' ≠ 0 := by
    rintro rfl
    exact (mul_pos pos (Real.log_pos (x := p') (mod_cast hp'.one_lt))).ne' (by rw [eq']; simp)
  have : (p : ℝ) ^ n' = p' ^ n := by
    refine Real.log_injOn_pos (mem_Ioi.2 (mod_cast pow_pos hp.pos _))
      (mem_Ioi.2 (mod_cast pow_pos hp'.pos _)) (mul_left_cancel₀ pos.ne' ?_)
    rw [Real.log_pow, Real.log_pow]
    linear_combination n' * eq - n * eq'
  have : p ^ n' = p' ^ n := mod_cast this
  exact Nat.prime_eq_prime_of_dvd_pow hp hp' (this ▸ dvd_pow_self p ne)

theorem exists_le_norm_windowTransform (hq : 1 < q) : ∃ c > 0, ∀ (z : ℂ) (R : ℝ), ‖z‖ ≤ R →
    2 / 5 ≤ |z.re| ∨ Real.cos (z.im * Real.log q) ≤ 0 → c / R ≤ ‖windowTransform q z‖ := by
  have log_pos := Real.log_pos hq
  refine ⟨1 - Real.exp (-(2 / 5) * Real.log q), sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)),
    fun z R le far => div_le_of_le_mul₀ ((norm_nonneg z).trans le) (norm_nonneg _) ?_⟩
  grw [← le, ← norm_mul, mul_comm _ z, mul_windowTransform hq]
  obtain far | far := far
  · grw [← abs_norm_sub_norm_le, norm_exp, re_mul_ofReal, norm_one]
    obtain right | left := le_abs.1 far
    · grw [← le_abs_self, ← Real.add_one_le_exp, ← Real.add_one_le_exp]
      nlinarith
    · grw [← neg_le_abs, neg_sub, le_neg.1 left]
  · grw [← abs_re_le_norm, ← neg_le_abs, sub_re, exp_re, im_mul_ofReal, far, ← Real.exp_nonneg (-_ * _)]
    simp

theorem exists_norm_le_of_weight_mul (hq : 1 < q) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G strip) {C : ℝ}
    (hC : ∀ s ∈ strip, ‖autocorrelationTransform q s * G s‖ ≤ C) :
    ∃ A > 0, ∀ s : ℂ, s.re ∈ Icc (3 / 5) (7 / 5) → ‖G s‖ ≤ A * (1 + s.im ^ 2) ^ 2 := by
  obtain ⟨c, hc, wide⟩ := exists_le_norm_windowTransform hq
  obtain ⟨c', hc', narrow⟩ := exists_le_norm_windowTransform (q := 9 / 8) (by norm_num)
  have log_pos := Real.log_pos hq
  set B := 4 + 3 * π / Real.log q with hB
  refine ⟨(|C| + 1) / (8 * c * c') ^ 2 * (B ^ 2 + 1) ^ 2, by positivity, fun s hs => ?_⟩
  obtain ⟨T, lt, le, cos⟩ : ∃ T, |s.im| < T ∧ 4 + T ≤ B + |s.im| ∧ Real.cos (T * Real.log q) ≤ 0 := by
    refine ⟨(⌈|s.im| * Real.log q / (2 * π)⌉₊ * (2 * π) + π) / Real.log q, ?_, ?_, ?_⟩
    · grw [← Nat.le_ceil, div_mul_cancel₀ _ (by positivity), lt_div_iff₀ log_pos]
      linarith [Real.pi_pos]
    · grw [Nat.ceil_lt_add_one (by positivity), hB]
      exact le_of_eq (by field)
    · rw [div_mul_cancel₀ _ log_pos.ne', Real.cos_nat_mul_two_pi_add_pi]
      norm_num
  have hT : 0 < T := (abs_nonneg _).trans_lt lt
  let U := Ioo (3 / 5) (7 / 5) ×ℂ Ioo (-T) T
  have closed : closure U = Icc (3 / 5) (7 / 5) ×ℂ Icc (-T) T := by
    rw [closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by linarith)]
  have inside : ‖G s‖ ≤ (|C| + 1) / (8 * c * c') ^ 2 * ((4 + T) ^ 2) ^ 2 := by
    refine norm_le_of_forall_mem_frontier_norm_le (U := U)
      ((Metric.isBounded_Ioo ..).reProdIm (Metric.isBounded_Ioo ..))
      (hG.mono (closed ▸ fun z hz => mem_strip hz.1)).diffContOnCl (fun z hz => ?_)
      (closed ▸ ⟨hs, abs_le.1 lt.le⟩)
    rw [(isOpen_Ioo.reProdIm isOpen_Ioo).frontier_eq, closed] at hz
    obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, out⟩ := hz
    have size : ‖z‖ ≤ 2 + T := by
      grw [norm_le_abs_re_add_abs_im, abs_le.2 ⟨h₃, h₄⟩, abs_of_nonneg (by linarith)]
      linarith
    have side : 2 / 5 ≤ |(1 - z).re| ∨ Real.cos ((1 - z).im * Real.log q) ≤ 0 := by
      obtain eq | eq | eq | eq : z.re = 3 / 5 ∨ z.re = 7 / 5 ∨ z.im = -T ∨ z.im = T := by
        simp only [mem_reProdIm, mem_Ioo] at out
        grind
      all_goals norm_num [eq, cos]
    have lower : (8 * (c / (4 + T) * (c' / (4 + T)))) ^ 2 ≤ ‖autocorrelationTransform q z‖ := by
      simp only [sq, autocorrelationTransform, trapezoidTransform, norm_mul, Complex.norm_ofNat]
      gcongr
      · exact wide _ _ (by linarith) (.inl (le_abs.2 (.inl (by linarith))))
      · exact narrow _ _ (by grw [norm_add_le, norm_one]; linarith) (.inl (le_abs.2 (.inl (by simp; linarith))))
      · exact wide _ _ (by grw [norm_sub_le, norm_one]; linarith) side
      · exact narrow _ _ (by grw [norm_add_le, norm_sub_le, norm_one]; linarith)
          (.inl (le_abs.2 (.inl (by simp; linarith))))
    have upper := (hC z (mem_strip ⟨h₁, h₂⟩)).trans ((le_abs_self C).trans (lt_add_one _).le)
    grw [← upper, norm_mul, ← lower]
    exact le_of_eq (by field)
  have : (4 + T) ^ 2 ≤ (B ^ 2 + 1) * (1 + s.im ^ 2) := by
    grw [le, ← sq_abs s.im]
    nlinarith [sq_nonneg (B * |s.im| - 1)]
  grw [inside, this, mul_pow (B ^ 2 + 1), ← mul_assoc]

theorem BoundedForWidth.continues {p p' : ℕ} (h : BoundedForWidth b δ p) (h' : BoundedForWidth b δ p')
    (hp : p.Prime) (hp' : p'.Prime) (ne : p ≠ p') (summable : LSeriesSummable b (7 / 5)) :
    Continues b δ := by
  classical
  obtain ⟨F, ⟨hF, C, hC⟩, eq⟩ := h
  obtain ⟨F', ⟨hF', -⟩, eq'⟩ := h'
  have either {s : ℂ} (hs : s ∈ strip) (zero) := mt (eq_of_autocorrelationTransform_eq_zero hp hp' hs zero) ne
  have hw := differentiable_autocorrelationTransform p
  have hw' := differentiable_autocorrelationTransform p'
  set w := autocorrelationTransform p
  set w' := autocorrelationTransform p'
  have cross : ∀ s ∈ strip, F s * w' s = F' s * w s := by
    refine ((hF.mul hw'.differentiableOn).analyticOnNhd isOpen_strip).eqOn_of_preconnected_of_eventuallyEq
      ((hF'.mul hw.differentiableOn).analyticOnNhd isOpen_strip)
      ((convex_Ioo _ _).linear_preimage reLm).isPreconnected (z₀ := 7 / 5) (mem_strip (by norm_num)) ?_
    filter_upwards [(continuous_re.tendsto _).eventually_const_lt (u := 1) (by norm_num)] with s hs
    simp only [Pi.mul_apply, eq s hs, eq' s hs]
    ring
  obtain ⟨G, both⟩ : ∃ G : ℂ → ℂ, ∀ s ∈ strip, w s * G s = F s ∧ w' s * G s = F' s := by
    refine ⟨fun s => if w s = 0 then F' s / w' s else F s / w s, fun s hs => ?_⟩
    have := cross s hs
    have := either hs
    grind
  have quotient {w F : ℂ → ℂ} {s : ℂ} (hs : s ∈ strip) (hw : Differentiable ℂ w) (ne : w s ≠ 0)
      (hF : DifferentiableOn ℂ F strip) (eq : ∀ s ∈ strip, w s * G s = F s) : DifferentiableAt ℂ G s := by
    refine ((hF.differentiableAt (isOpen_strip.mem_nhds hs)).div (hw s) ne).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_strip.mem_nhds hs, (hw s).continuousAt.eventually_ne ne] with z hz ne
    simp [← eq z hz, ne]
  have hG : DifferentiableOn ℂ G strip := fun s hs => DifferentiableAt.differentiableWithinAt <| by
    by_cases zero : w s = 0
    · exact quotient hs hw' (either hs zero) hF' fun s hs => (both s hs).2
    · exact quotient hs hw zero hF fun s hs => (both s hs).1
  obtain ⟨A, hA, growth⟩ := exists_norm_le_of_weight_mul (q := p) (C := C) (mod_cast hp.one_lt) hG
    fun s hs => (both s hs).1 ▸ hC s hs
  refine ⟨summable, G, A, hA, hG.mono fun _ => mem_strip, growth, fun s re => ?_⟩
  have hs : s ∈ strip := mem_strip (by norm_num [re])
  by_cases zero : w s = 0
  · exact mul_left_cancel₀ (either hs zero) ((both s hs).2.trans (eq' s (by linarith)))
  · exact mul_left_cancel₀ zero ((both s hs).1.trans (eq s (by linarith)))

end FontaineMazurTheory.Primes
