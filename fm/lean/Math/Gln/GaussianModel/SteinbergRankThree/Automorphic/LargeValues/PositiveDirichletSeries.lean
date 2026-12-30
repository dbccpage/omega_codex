import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.CriticalLineIntegral
import Gln.GaussianModel.RankTwo.Automorphic.Twists.RieszMeans
import Mathlib.Analysis.Complex.BorelCaratheodory

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open Filter MeasureTheory ContDiff Complex Set ComplexConjugate Real Second Convolution
open GaussianFoundations.HeckeCharacters₂ (lap vert vert_lap)
open Automorphic (bump)
open Automorphic.Twists

structure Kernel (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  zero (x) : 2 ≤ |x| → φ x = 0
  nonneg (x) : 0 ≤ φ x
  pos : 0 < φ 0
  definite (ξ) : transform (φ ·) ξ = ‖transform (φ ·) ξ‖

theorem exists_kernel : ∃ φ, Kernel φ := by
  have d : ContDiff ℝ ∞ bump := expNegInvGlue.contDiff.comp (by fun_prop)
  have c : HasCompactSupport bump := bump_compact.comp_left (g := re) rfl
  have p (x) : 0 ≤ bump x := expNegInvGlue.nonneg _
  have e (x) : bump (-x) = bump x := by simp [bump]
  have := d.continuous
  refine ⟨fun x => ∫ y, bump y * bump (x - y), c.contDiff_convolution_right (.mul ℝ ℝ) d.continuous.locallyIntegrable d, fun x l => ?_,
    fun x => integral_nonneg fun y => mul_nonneg (p _) (p _), ?_, fun ξ => ?_⟩
  · refine integral_eq_zero_of_ae (.of_forall fun y => mul_eq_zero.2 ?_)
    exact (le_total 1 |y|).imp bump_eq_zero fun h => bump_eq_zero (by linarith [abs_sub_abs_le_abs_sub x y])
  · refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (by fun_prop) c.mul_right (fun y => mul_nonneg (p _) (p _)) ?_
    simp [bump]
  let f (y : ℝ) := cexp (ξ * I * y) * bump y
  have i : Integrable f := Continuous.integrable_of_hasCompactSupport (by fun_prop) bump_compact.mul_left
  have r : conj (∫ y, f y) = ∫ y, f y := by
    rw [← integral_conj, ← integral_neg_eq_self]; simp [f, ← exp_conj, e]
  have : transform (fun x => (∫ y, bump y * bump (x - y) : ℝ)) ξ = (‖∫ y, f y‖ ^ 2 / (2 * π) : ℝ) := by
    rw [transform_eq, ofReal_div, ofReal_pow, ← mul_conj', r]
    refine congr($(Eq.trans ?_ (integral_convolution (.mul ℝ ℂ) i i)) / $(by simp))
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [← integral_complex_ofReal, ← integral_const_mul, convolution, ContinuousLinearMap.mul_apply', f]
    congr! 2 with y
    rw [mul_mul_mul_comm, ← Complex.exp_add]; push_cast; ring_nf
  rw [this, norm_real, Real.norm_of_nonneg (by positivity)]

variable {φ : ℝ → ℝ} {f : ℂ → ℂ} {U R : ℝ}

theorem Kernel.compact (k : Kernel φ) : HasCompactSupport φ := .intro (isCompact_closedBall 0 2) fun x h => k.zero x (le_of_lt (by simpa using h))

theorem slow_of_re (d : DifferentiableOn ℂ f {w | -(1 / 2) < w.re}) (u : 0 < U) (r : 0 ≤ R)
    (h : ∀ w : ℂ, -(1 / 2) < w.re → (f w).re ≤ U * (1 + |w.im|)) {M} (b : ∀ w : ℂ, w.re = R → ‖f w‖ ≤ M) : Slow f 0 R := by
  have m : 0 ≤ M := (norm_nonneg _).trans (b R rfl)
  refine ⟨d.mono fun w m => lt_of_lt_of_le (b := 0) (by norm_num) m.1, 4 * U * (1 + (R + 1 / 2)) * R + 2 * M * (R + 1 / 2 + R), by positivity, 1, fun w m => ?_⟩
  have a {z : ℂ} (m : z ∈ Metric.ball 0 (R + 1 / 2)) : -(1 / 2) < (R + w.im * I + z).re := by
    have := (abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 m))).1
    simp; linarith
  have n : ‖(w.re - R : ℂ)‖ ≤ R := by rw [← ofReal_sub, norm_real]; exact abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩
  have := borelCaratheodory (f := fun z => f (R + w.im * I + z)) (R := R + 1 / 2) (z := w.re - R) (M := U * ((1 + |w.im|) * (1 + (R + 1 / 2))))
    (by positivity) (d.comp (by fun_prop) fun _ => a) (fun z m => (h _ (a m)).trans <| by
      rw [add_im]; grw [one_add_abs_le, abs_im_le_norm z, mem_ball_zero_iff.1 m]; simp) (by positivity) (mem_ball_zero_iff.2 (by linarith))
  rw [show R + w.im * I + (w.re - R) = w by linear_combination re_add_im w] at this
  grw [this, ← show 1 / 2 ≤ R + 1 / 2 - ‖(w.re - R : ℂ)‖ by linarith, n, b _ (by simp)]
  linarith [show 0 ≤ M * (R + 1 / 2 + R) * |w.im| by positivity]

theorem Kernel.dominate (k : Kernel φ) (ι : Type) [Countable ι] : ∃ C ≥ 0, ∀ (f : ℂ → ℂ) (U R : ℝ) (c : ι → ℂ) (x : ι → ℝ),
    DifferentiableOn ℂ f {w | -(1 / 2) < w.re} → 0 < U → 1 ≤ R → (∀ w : ℂ, -(1 / 2) < w.re → (f w).re ≤ U * (1 + |w.im|)) → (∀ n, 0 ≤ x n) →
    (∀ w : ℂ, w.re = R → HasSum (fun n => c n * cexp (-w * x n)) (f w)) →
      ∀ y ≥ 2, ‖∑' n, c n * φ (x n - y)‖ ≤ C * U + 2 * ‖∑' n, c n * φ (x n - 0)‖ := by
  have s : ContDiff ℝ ∞ fun x => (φ x : ℂ) := ofRealCLM.contDiff.comp k.smooth
  have K : HasCompactSupport fun x => (φ x : ℂ) := k.compact.comp_left ofReal_zero
  let T ξ := ‖transform (φ ·) ξ‖
  have p ξ : 0 ≤ T ξ := norm_nonneg _
  have j : Integrable fun ξ => T ξ * (1 + |ξ|) := by
    obtain ⟨C, _, h⟩ := transform_le s K 3
    have := continuous_transform s.continuous K
    refine (integrable_inv_one_add_sq.const_mul C).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    unfold T
    grw [h, show 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 by linarith [sq_abs ξ, abs_nonneg ξ]]
    field_simp; rfl
  refine ⟨4 * ∫ ξ, T ξ * (1 + |ξ|), by positivity, fun f U R c x d u o h n e y l => ?_⟩
  have z : 0 ≤ R := by positivity
  have a := thin_lap s K o <| slow_of_re d u z h (M := ∑' n, ‖c n‖ * rexp (-(R * x n))) fun w r => by
    rw [← (e w r).tsum_eq]
    exact (norm_tsum_le_tsum_norm (e w r).summable.norm).trans (by simp [Complex.norm_exp, r])
  have i : Integrable fun t : ℝ => lap (φ ·) (R + t * I) := by simpa using (thin_lap s K o (Slow.sum {()} 1 0)).integrable ⟨z, le_rfl⟩
  let g (ξ : ℝ) := T ξ * f (ξ * I)
  have eg ξ : g ξ = f (ξ * I) * lap (φ ·) (ξ * I) / (2 * π) := by simp only [g, T, ← k.definite]; rw [transform_eq]; ring
  have ig : Integrable g := by simpa [← eg] using (a.integrable ⟨le_rfl, z⟩).div_const (2 * π : ℂ)
  have v (y : ℝ) : ∑' n, c n * φ (x n - y) = ∫ ξ : ℝ, cexp (ξ * I * y) * g ξ := by
    have := (hasSum_line e i y).tsum_eq
    simp only [vert_lap s.continuous ((fast s.continuous K).exp_mul' R).integrable i, ← a.shift z, neg_sub] at this
    simp [this, vert, eg, ← mul_div_assoc, integral_div]
  have ie {g : ℝ → ℂ} (i : Integrable g) : Integrable fun ξ : ℝ => cexp (ξ * I * y) * g ξ :=
    i.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ => by simp [Complex.norm_exp])
  have m : ∫ ξ : ℝ, cexp (ξ * I * y) * conj (g ξ) = 0 := by
    simpa [fun i => k.zero (x i + y) (le_abs.2 (.inl (by linarith [n i]))), ← integral_conj, ← exp_conj] using congr(conj $(v (-y))).symm
  have r : Integrable fun ξ => (g ξ).re := ig.re
  calc _ = ‖∫ ξ : ℝ, cexp (ξ * I * y) * g ξ + cexp (ξ * I * y) * conj (g ξ)‖ := by
        rw [integral_add (ie ig) (ie (g := fun ξ => conj (g ξ)) (conjCLE.integrable_comp_iff.2 ig)), v, m, add_zero]
    _ ≤ ∫ ξ, 4 * U * (T ξ * (1 + |ξ|)) - 2 * (g ξ).re := by
        refine norm_integral_le_of_norm_le ((j.const_mul _).sub (r.const_mul _)) (.of_forall fun ξ => ?_)
        have b : (g ξ).re ≤ T ξ * (U * (1 + |ξ|)) := by
          rw [re_ofReal_mul]; grw [h _ (by simp)]; simp
        rw [← mul_add, add_conj, norm_mul, show ‖cexp (ξ * I * y)‖ = 1 by simp [Complex.norm_exp], one_mul, norm_real]
        exact abs_le.2 ⟨by linarith [show 0 ≤ U * (T ξ * (1 + |ξ|)) by positivity], by linarith⟩
    _ ≤ _ := by
        rw [integral_sub (j.const_mul _) (r.const_mul _), integral_const_mul, integral_const_mul, v, show ∫ ξ, (g ξ).re = (∫ ξ, g ξ).re from integral_re ig]
        simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
        linarith [(abs_le.1 (abs_re_le_norm (∫ ξ, g ξ))).1]

end SteinbergRankThree.Analysis.Detect
