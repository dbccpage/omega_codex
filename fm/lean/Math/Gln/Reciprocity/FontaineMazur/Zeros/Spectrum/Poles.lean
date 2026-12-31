import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas

noncomputable section

open Complex Set Filter Topology Metric

namespace FontaineMazurTheory.Zeros.Spectrum

structure IsZeroFamily {ι : Type} (ρ : ι → ℂ) : Prop where
  re_eq : ∀ i, (ρ i).re = 1 / 2
  summable : Summable fun i => ((1 + |(ρ i).im|) ^ 4)⁻¹

structure Decays (κ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ κ
  bound : ∀ R, ∃ C, ∀ z : ℂ, |z.re| ≤ R → (1 + |z.im|) ^ 4 * ‖κ z‖ ≤ C

structure ContinuesOn (L M : ℂ → ℂ) (U : Set ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ M U
  re_eq : ∀ s ∈ U, M s = 0 → s.re = 1 / 2
  eq : ∀ s ∈ U, 1 < s.re → M s = L s

variable {ι : Type} {ρ : ι → ℂ} {κ L G : ℂ → ℂ}

theorem IsZeroFamily.finite (hρ : IsZeroFamily ρ) (R : ℝ) : {i | |(ρ i).im| ≤ |R|}.Finite := by
  refine (eventually_cofinite.1 (hρ.summable.tendsto_cofinite_zero.eventually_lt_const
    (u := ((1 + |R|) ^ 4)⁻¹) (by positivity))).subset fun i (hi : (_ : ℝ) ≤ _) => not_lt.2 ?_
  gcongr ((1 + ?_) ^ 4)⁻¹

theorem IsZeroFamily.exists_majorant (hρ : IsZeroFamily ρ) (hκ : Decays κ) (R : ℝ) :
    ∃ b : ι → ℝ, Summable b ∧ ∀ i s, ‖s‖ ≤ R → ‖κ (ρ i - s)‖ ≤ b i := by
  obtain ⟨C, hC⟩ := hκ.bound (1 + R)
  refine ⟨_, hρ.summable.mul_right ((1 + R) ^ 4 * C), fun i s hs => ?_⟩
  have re := abs_le.1 ((abs_re_le_norm s).trans hs)
  have : 1 + |(ρ i).im| ≤ (1 + R) * (1 + |(ρ i - s).im|) := by
    rw [sub_im]
    nlinarith [abs_sub_abs_le_abs_sub (ρ i).im s.im, abs_im_le_norm s, norm_nonneg s, abs_nonneg ((ρ i).im - s.im)]
  grw [le_inv_mul_iff₀ (by positivity), this, mul_pow, mul_assoc, hC]
  rw [sub_re, hρ.re_eq, abs_le]
  constructor <;> linarith

theorem IsZeroFamily.summable_comp (hρ : IsZeroFamily ρ) (hκ : Decays κ) (s : ℂ) : Summable fun i => κ (ρ i - s) :=
  let ⟨_, hb, le⟩ := hρ.exists_majorant hκ ‖s‖
  hb.of_norm_bounded fun i => le i s le_rfl

theorem IsZeroFamily.summable_div (hρ : IsZeroFamily ρ) (hκ : Decays κ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun i => κ (ρ i - s) / (s - ρ i) := by
  refine ((hρ.summable_comp hκ s).norm.div_const (1 / 2)).of_norm_bounded fun i => ?_
  rw [norm_div]
  gcongr
  linarith [re_le_norm (s - ρ i), sub_re s (ρ i), hρ.re_eq i]

theorem IsZeroFamily.differentiable_tsum (hρ : IsZeroFamily ρ) (hκ : Decays κ) :
    Differentiable ℂ fun s => ∑' i, κ (ρ i - s) := fun s =>
  let ⟨_, hb, le⟩ := hρ.exists_majorant hκ (‖s‖ + 1)
  have := hκ.differentiable
  (differentiableOn_tsum_of_summable_norm hb (fun _ => by fun_prop) isOpen_ball
    fun i z hz => le i z (mem_ball_zero_iff.1 hz).le).differentiableAt (isOpen_ball.mem_nhds (by simp))

theorem Decays.exists_regular_part (hκ : Decays κ) (one : κ 0 = 1) :
    ∃ d, Differentiable ℂ d ∧ ∀ s z, s ≠ z → κ (z - s) / (s - z) = (s - z)⁻¹ + d (z - s) := by
  refine ⟨-dslope κ 0, (differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 hκ.1.differentiableOn)).neg, fun s z ne => ?_⟩
  rw [Pi.neg_apply, dslope_of_ne _ (sub_ne_zero.2 ne.symm), slope_def_field, one, sub_zero, ← div_neg, neg_sub]
  ring

theorem exists_continuesOn_ball (hρ : IsZeroFamily ρ) (hκ : Decays κ) (one : κ 0 = 1) {c : ℂ} {r : ℝ}
    (hG : DifferentiableOn ℂ G (ball c r))
    (hL : ∀ s, 1 < s.re → L s ≠ 0 ∧ HasDerivAt L (L s * (∑' i, κ (ρ i - s) / (s - ρ i) + G s)) s) :
    ∃ M, ContinuesOn L M (ball c r) := by
  obtain ⟨R, hR⟩ := (isBounded_ball (x := c) (r := r)).exists_norm_le
  obtain ⟨S, hS⟩ := (hρ.finite (R + 1)).exists_finset
  obtain ⟨b, hb, le⟩ := hρ.exists_majorant hκ R
  obtain ⟨d, hd, split⟩ := hκ.exists_regular_part one
  have := hκ.differentiable
  have far (i : {i // i ∉ S}) (s) (hs : s ∈ ball c r) : 1 ≤ ‖s - ρ i‖ := by
    have : |R + 1| < |(ρ i).im| := not_le.1 (mt (hS i).2 i.2)
    linarith [le_abs_self (R + 1), abs_im_le_norm (ρ i), norm_le_insert s (ρ i), hR s hs]
  have tail : DifferentiableOn ℂ (fun s => ∑' i : {i // i ∉ S}, κ (ρ i - s) / (s - ρ i)) (ball c r) :=
    differentiableOn_tsum_of_summable_norm (hb.subtype _)
      (fun i => .div (by fun_prop) (by fun_prop) fun s hs => norm_pos_iff.1 (one_pos.trans_le (far i s hs))) isOpen_ball
      fun i s hs => (norm_div _ _).trans_le ((div_le_self (norm_nonneg _) (far i s hs)).trans (le i s (hR s hs)))
  obtain ⟨H, hH⟩ := ((tail.fun_add hG).fun_add (g := fun s => ∑ i ∈ S, d (ρ i - s)) (by fun_prop)).isExactOn_ball
  have diff : DifferentiableOn ℂ H (ball c r) := fun s hs => (hH s hs).differentiableAt.differentiableWithinAt
  let M (s : ℂ) := (∏ i ∈ S, (s - ρ i)) * exp (H s)
  have hM : DifferentiableOn ℂ M (ball c r) := .mul (by fun_prop) diff.cexp
  have zeros (s) (h : M s = 0) : s.re = 1 / 2 := by
    obtain ⟨i, -, rfl⟩ : ∃ i ∈ S, s = ρ i := by simpa [M, Finset.prod_eq_zero_iff, sub_eq_zero] using h
    exact hρ.re_eq i
  have ne {s : ℂ} (hs : 1 < s.re) : M s ≠ 0 := fun h => by linarith [zeros s h]
  obtain ⟨z, hz, eq⟩ := (logDeriv_eqOn_iff (s := ball c r ∩ {s | 1 < s.re})
    (fun s hs => (hL s hs.2).2.differentiableAt.differentiableWithinAt) (hM.mono inter_subset_left)
    (isOpen_ball.inter (isOpen_lt continuous_const continuous_re)) ((convex_ball _ _).inter (convex_halfSpace_re_gt 1)).isPreconnected
    (fun s hs => ne hs.2) fun s hs => (hL s hs.2).1).1 fun s ⟨mem, (hs : 1 < s.re)⟩ => by
      have off (i) : s ≠ ρ i := fun h => by linarith [h ▸ hρ.re_eq i]
      rw [logDeriv_apply, (hL s hs).2.deriv, mul_div_cancel_left₀ _ (hL s hs).1, ← (hρ.summable_div hκ hs).sum_add_tsum_subtype_compl S,
        CompatibilityTheory.logDeriv_mul (f := fun s => ∏ i ∈ S, (s - ρ i)) (g := fun s => exp (H s)) s (left_ne_zero_of_mul (ne hs)) (exp_ne_zero _)
          (by fun_prop) (hH s mem).cexp.differentiableAt,
        CompatibilityTheory.logDeriv_prod (f := fun i s => s - ρ i) (fun i _ => sub_ne_zero.2 (off i)) (by fun_prop)]
      simp [logDeriv_apply, (hH s mem).cexp.deriv, split s _ (off _), Finset.sum_add_distrib]
      ring
  exact ⟨z • M, hM.const_smul z, fun s _ h => zeros s ((mul_eq_zero.1 h).resolve_left hz), fun s mem hs => (eq ⟨mem, hs⟩).symm⟩

theorem exists_continuesOn_of_balls (h : ∀ c r, ball c r ⊆ {s | 0 < s.re} → ∃ M, ContinuesOn L M (ball c r)) :
    ∃ M, ContinuesOn L M {s | 0 < s.re} := by
  have inside {r : ℝ} (hr : 0 < r) (s : ℂ) : s ∈ ball (r : ℂ) r ↔ normSq s < 2 * r * s.re := by
    rw [mem_ball_iff_norm, norm_def, Real.sqrt_lt' hr]
    simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
    constructor <;> intro <;> linarith
  have near (s : ℂ) (hs : 0 < s.re) : ∃ c r M, s ∈ ball c r ∧ 2 ∈ ball c r ∧ ContinuesOn L M (ball c r) := by
    obtain ⟨r, one, large⟩ := ((eventually_gt_atTop 1).and (eventually_gt_atTop (normSq s / s.re))).exists
    have pos := one_pos.trans one
    rw [div_lt_iff₀ hs] at large
    obtain ⟨M, hM⟩ := h r r fun z hz => show 0 < z.re by nlinarith [(inside pos z).1 hz, normSq_nonneg z]
    exact ⟨_, _, M, (inside pos s).2 (by nlinarith), (inside pos 2).2 (by simpa), hM⟩
  choose! c r M mem two hM using near
  refine ⟨fun s => M s s, fun s hs => ?_, fun s hs => (hM s hs).2 s (mem s hs), fun s hs => (hM s hs).3 s (mem s hs)⟩
  have nhd := isOpen_ball.mem_nhds (mem s hs)
  refine (((hM s hs).1.differentiableAt nhd).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [nhd, (isOpen_lt continuous_const continuous_re).mem_nhds hs] with z close hz
  refine (((hM z hz).1.analyticOnNhd isOpen_ball).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (((hM s hs).1.analyticOnNhd isOpen_ball).mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    ⟨two z hz, two s hs⟩ ?_ ⟨mem z hz, close⟩
  filter_upwards [isOpen_ball.mem_nhds (two z hz), isOpen_ball.mem_nhds (two s hs),
    (isOpen_lt continuous_const continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by simp)] with w h₁ h₂ hw
  rw [(hM z hz).3 w h₁ hw, (hM s hs).3 w h₂ hw]

end FontaineMazurTheory.Zeros.Spectrum
