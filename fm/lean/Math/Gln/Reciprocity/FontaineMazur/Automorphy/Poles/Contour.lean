import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Zeros
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Denominators
import Gln.Reciprocity.FontaineMazur.Primes.Contour

open MeasureTheory Real Set Filter Topology Metric FontaineMazurTheory.Weil
open Complex (I)
open scoped FourierTransform

namespace FontaineMazurTheory.Automorphy.Poles

variable {α : ℝ → ℝ}

theorem halfLineExponentialBound_of_isTest (hα : IsTest α) (σ : ℝ) : ∃ r M, HalfLineExponentialBound r M σ fun t => α t := by
  obtain ⟨R, pos, h⟩ := hα.exists_eq_zero
  exact ⟨-R, HalfLineExponentialBound.of_compact (r' := R) (Complex.continuous_ofReal.comp hα.continuous)
    (fun t ht => by simp [h t (by grind)]) (fun t ht => by simp [h t (by grind)]) σ⟩

theorem integrable_of_isTest (hα : IsTest α) (z : ℂ) : Integrable fun t : ℝ => Complex.exp (-z * t) * α t :=
  let ⟨_, _, h⟩ := halfLineExponentialBound_of_isTest hα (z.re - 1)
  h.integrable (by simp)

theorem exists_isWeight {R : ℝ} (hR : 1 ≤ R) : ∃ α, IsTest α ∧ IsWeight R fun t => α t := by
  obtain ⟨g, hg, g0, one, left, right⟩ := exists_test_deg_eq_one (by positivity : 0 < 1 / (4 * R))
  have le : 1 / (4 * R) ≤ 1 := by rw [div_le_one] <;> linarith
  have hα := hg.smul 2
  refine ⟨_, hα, Complex.continuous_ofReal.comp hα.continuous, fun t ht => by simp [left t (by linarith)],
    fun t ht => by simp [right t (by linarith)], fun z hz => ?_⟩
  have near : ‖laplace (fun t => ((2 : ℝ) • g) t) z - ∫ t, (((2 : ℝ) • g) t : ℂ)‖ ≤ deg g := by
    rw [laplace, ← integral_sub (integrable_of_isTest hα z) (by exact hα.integrable.ofReal)]
    refine norm_integral_le_of_norm_le hg.integrable (.of_forall fun t => ?_)
    rcases le_total t 0 with h | h
    · simp [left t h]
    rcases le_total (1 / (4 * R)) t with h' | h'
    · simp [right t h']
    have small : ‖-z * t‖ ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at h'
      rw [norm_mul, norm_neg, Complex.norm_of_nonneg h]; nlinarith
    have : 0 ≤ g t := g0 t
    rw [← sub_one_mul, norm_mul, Pi.smul_apply, smul_eq_mul, Complex.norm_of_nonneg (by positivity)]
    nlinarith [Complex.norm_exp_sub_one_le (small.trans (by norm_num))]
  rw [integral_complex_ofReal, ← deg, deg_smul, one, norm_sub_rev] at near
  have := (norm_sub_norm_le _ _).trans near
  rw [Complex.norm_of_nonneg (by norm_num)] at this
  linarith

theorem exists_laplace_le (hα : IsTest α) (R : ℝ) (A : ℕ) :
    ∃ K > 0, ∀ z : ℂ, |z.re| ≤ R → (1 + |z.im|) ^ A * ‖laplace (fun t => α t) z‖ ≤ K := by
  induction A generalizing α with
  | zero =>
    obtain ⟨r, M, h⟩ := halfLineExponentialBound_of_isTest hα (-R - 1)
    refine ⟨exp (M + (2 * R + 1) * |r|), exp_pos _, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := abs_le.1 hz
    rw [pow_zero, one_mul]
    exact (h.norm_laplace_le (by linarith)).trans (exp_le_exp.2 (by nlinarith [neg_le_abs r, abs_nonneg r]))
  | succ A ih =>
    obtain ⟨K, pos, h⟩ := ih hα
    obtain ⟨K', pos', h'⟩ := ih hα.deriv
    refine ⟨K + K', by positivity, fun z hz => ?_⟩
    have i₁ := integrable_of_isTest hα z
    have i₂ := integrable_of_isTest hα.deriv z
    have eq := integral_eq_zero_of_hasDerivAt_of_integrable (fun t : ℝ =>
      (((hasDerivAt_id' t).ofReal_comp.const_mul (-z)).cexp.mul (hα.differentiable t).hasDerivAt.ofReal_comp).congr_deriv
        (by simp only [Pi.sub_apply]; push_cast; ring)) (i₂.sub (i₁.const_mul z)) i₁
    rw [integral_sub' i₂ (i₁.const_mul z), sub_eq_zero, integral_const_mul] at eq
    have k := h' z hz
    grw [laplace, eq, ← laplace, norm_mul, ← Complex.abs_im_le_norm z] at k
    rw [pow_succ]; linarith [h z hz]

theorem differentiableAt_of_discs {f : ℂ → ℂ} {F : ℝ → ℂ → ℂ} {R : ℝ} (hR : 21 ≤ R)
    (hF : ∀ t : ℝ, Extends R 18 (fun s => f (s + t * I)) (F t)) {z : ℂ} (hz : |z.re| < R - 1) :
    DifferentiableAt ℂ (fun s : ℂ => F s.im s.re) z := by
  have re (s : ℂ) : s - s.im * I = s.re := sub_eq_of_eq_add s.re_add_im.symm
  have d : DifferentiableAt ℂ (fun s => F z.im (s - z.im * I)) z :=
    ((hF z.im).1.differentiableAt (isOpen_ball.mem_nhds (by simp [re]; linarith))).comp z (by fun_prop)
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [(Complex.continuous_re.tendsto z).abs.eventually_lt_const hz,
    ((Complex.continuous_im.tendsto z).sub_const z.im).abs.eventually_le_const (u := 1) (by simp)] with s h₁ h₂
  have k := (hF z.im).shift (r := R - 1) (z := (s.im - z.im : ℝ) * I) (σ' := 18)
    (by rw [norm_mul, Complex.norm_real, Complex.norm_I, norm_eq_abs]; linarith) (by simp)
  have sub : ball (0 : ℂ) (R - 1) ⊆ ball 0 R := ball_subset_ball (by linarith)
  refine (eqOn_ball (by linarith) ((hF s.im).1.mono sub) k.1 (fun w hw lt => ?_) (by simpa)).trans (congrArg (F z.im) ?_)
  · rw [(hF s.im).2 w (sub hw) lt, k.2 w hw lt]; push_cast; ring_nf
  · rw [← re]; push_cast; ring

theorem exists_norm_shiftSum_le (hα : IsTest α) {R r : ℝ} (hr : 19 ≤ r) (hR : r + 2 ≤ R) (A : ℕ) :
    ∃ K > 0, ∀ {ι : Type} [Countable ι] {ℓ : ι → ℝ} {c : ι → ℂ} {M₀ M M' : ℝ}, AbsSumLEExp ℓ c M₀ 3 →
      (∀ t : ℝ, ∃ F, Extends R 18 (fun s => dirichlet ℓ c (s + t * I)) F ∧ ‖F (-r : ℝ)‖ ≤ M * (1 + |t|) ^ A ∧
        ∀ y : ℝ, |y| ≤ r → ‖F y‖ ≤ M' * (1 + |t|) ^ A) →
      ∀ x, ‖shiftSum ℓ c (fun t => α t) x‖ ≤ K * M * exp (-r * x) := by
  obtain ⟨K, pos, hK⟩ := exists_laplace_le hα r (A + 2)
  refine ⟨K / 2, by positivity, fun {ι} _ {ℓ c M₀ M M'} hc h x => ?_⟩
  choose F hF left bound using h
  let Φ (z : ℂ) := F z.im z.re * laplace (fun t => α t) z
  have le {z : ℂ} {M} (hz : |z.re| ≤ r) (h : ‖F z.im z.re‖ ≤ M * (1 + |z.im|) ^ A) : ‖Φ z‖ ≤ M * K * (1 + z.im ^ 2)⁻¹ := by
    have : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (by positivity)
    grw [le_mul_inv_iff₀ (by positivity), norm_mul, h, ← hK z hz,
      show 1 + z.im ^ 2 ≤ (1 + |z.im|) ^ 2 by nlinarith [sq_abs z.im, abs_nonneg z.im]]
    exact le_of_eq (by ring)
  have diff {z : ℂ} (hz : |z.re| ≤ r) : DifferentiableAt ℂ Φ z :=
    let ⟨_, _, k⟩ := halfLineExponentialBound_of_isTest hα (z.re - 2)
    (differentiableAt_of_discs (by linarith) hF (by linarith)).mul (k.differentiableAt (by linarith))
  have r0 : 0 ≤ r := by linarith
  have move := Primes.integral_vertical_eq (f := fun z => Complex.exp (z * x) * Φ z) (C := exp (r * |x|) * (M' * K))
    (neg_le_self r0) (fun z hz => (DifferentiableAt.mul (by fun_prop) (diff (abs_le.2 hz))).differentiableWithinAt)
    fun z hz => by
      have hz : |z.re| ≤ r := abs_le.2 hz
      rw [norm_mul, mul_assoc, Complex.norm_exp, Complex.re_mul_ofReal]
      exact mul_le_mul (by grw [le_abs_self (z.re * x), abs_mul, hz]) (le hz (bound _ _ hz)) (norm_nonneg _) (exp_nonneg _)
  obtain ⟨_, _, cα⟩ := halfLineExponentialBound_of_isTest hα 3
  have hg := hc.causal cα
  have on (t : ℝ) : |(r + t * I).re| ≤ r := by simp [abs_of_nonneg r0]
  have line (t : ℝ) : laplace (shiftSum ℓ c fun t => α t) (r + t * I) = Φ (r + t * I) := by
    rw [hc.laplace_eq cα (by simp; linarith) (by simp; linarith)]
    simp [Φ, (hF t).2 r (by simp [abs_of_nonneg r0]; linarith) (by simp; linarith)]
  have int : Integrable fun t : ℝ => Φ (r + t * I) := (integrable_inv_one_add_sq.const_mul (M' * K)).mono'
    (continuous_iff_continuousAt.2 fun t => (diff (on t)).continuousAt.comp (f := fun t : ℝ => r + t * I)
      (by fun_prop)).aestronglyMeasurable (.of_forall fun t => by simpa using le (on t) (bound _ _ (on t)))
  have four := funext fun y => (laplace_line (shiftSum ℓ c fun t => α t) r y).trans (line _)
  have inv := (hg.integrable (z := r) (by simp; linarith)).fourierInv_fourier_eq
    (four ▸ int.comp_mul_left' two_pi_pos.ne') (v := x) (Continuous.continuousAt (.mul (by fun_prop) hg.1))
  have eq : shiftSum ℓ c (fun t => α t) x = |(2 * π)⁻¹| • ∫ t : ℝ, Complex.exp ((r + t * I) * x) * Φ (r + t * I) := by
    refine mul_left_cancel₀ (Complex.exp_ne_zero (-r * x)) (inv.symm.trans ?_)
    rw [four, fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul, ← Measure.integral_comp_mul_left,
      ← integral_const_mul]
    congr 1; ext y
    rw [smul_eq_mul, ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  have small := norm_integral_le_of_norm_le (f := fun t : ℝ => Complex.exp (((-r : ℝ) + t * I) * x) * Φ ((-r : ℝ) + t * I))
    ((integrable_inv_one_add_sq.const_mul (M * K)).const_mul (exp (-r * x))) (.of_forall fun t => by
      grw [norm_mul, le (M := M) (by simp [abs_of_nonneg r0]) (by simpa using left t)]
      simp [Complex.norm_exp])
  rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq] at small
  grw [eq, ← move, norm_smul, small, norm_eq_abs, abs_abs, abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp)

end FontaineMazurTheory.Automorphy.Poles
