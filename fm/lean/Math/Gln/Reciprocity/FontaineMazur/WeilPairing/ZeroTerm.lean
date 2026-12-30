import Gln.Reciprocity.FontaineMazur.WeilPairing.QuadraticForm
import Gln.Reciprocity.FontaineMazur.WeilPairing.ZetaZeros
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Basic

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Weil

variable {D E : ℝ → ℝ}

theorem IsSmooth.norm_hat_le_rpow (hD : IsSmooth D) (t : ℝ) : ‖hat D t‖ ≤
    (1 + |t|) ^ (-2 : ℝ) * (8 * ∫ v, exp (v / 2) * (|D v| + |deriv D v| + |deriv (deriv D) v|)) := by
  rw [rpow_neg (by positivity), rpow_two, le_inv_mul_iff₀ (by positivity)]
  exact hD.norm_hat_le t

theorem IsSmooth.integrable_hat_of {Z : Measure ℝ} (hD : IsSmooth D)
    (hZ : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) Z) : Integrable (hat D) Z :=
  (hZ.mul_const _).mono' hD.regular.continuous_hat.aestronglyMeasurable (.of_forall hD.norm_hat_le_rpow)

theorem IsSmooth.integrable_hat (hD : IsSmooth D) : Integrable (hat D) zeros :=
  hD.integrable_hat_of (integrable_zeros one_lt_two)

theorem norm_zeroKernel_le (D : ℝ → ℝ) (u t : ℝ) :
    ‖(Complex.exp ((1 / 2 - t * Complex.I) * u) * hat D t).re‖ ≤ exp (u / 2) * ‖hat D t‖ :=
  (Complex.abs_re_le_norm _).trans (by simp [Complex.norm_exp, div_eq_inv_mul])

theorem IsSmooth.integrable_zeroKernel (hD : IsSmooth D) (u : ℝ) :
    Integrable (fun t : ℝ => (Complex.exp ((1 / 2 - t * Complex.I) * u) * hat D t).re) zeros :=
  have := hD.regular.continuous_hat
  (hD.integrable_hat.norm.const_mul _).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall (norm_zeroKernel_le D u))

theorem zeroTerm_at_zero (D : ℝ → ℝ) : zeroTerm D 0 = ∫ t, (hat D t).re ∂zeros := by simp [zeroTerm]

@[simp] theorem zeroTerm_zero (u : ℝ) : zeroTerm 0 u = 0 := by simp [zeroTerm]

@[simp] theorem zeroTerm_smul (c : ℝ) (D : ℝ → ℝ) (u : ℝ) : zeroTerm (c • D) u = c * zeroTerm D u := by
  simp only [zeroTerm, hat_smul, mul_left_comm _ (c : ℂ), Complex.re_ofReal_mul, integral_const_mul]

theorem zeroTerm_add (hD : IsSmooth D) (hE : IsSmooth E) (u : ℝ) : zeroTerm (D + E) u = zeroTerm D u + zeroTerm E u := by
  simp only [zeroTerm, hat_add hD.regular hE.regular, mul_add, Complex.add_re]
  exact integral_add (hD.integrable_zeroKernel u) (hE.integrable_zeroKernel u)

theorem zeroTerm_sub (hD : IsSmooth D) (hE : IsSmooth E) (u : ℝ) : zeroTerm (D - E) u = zeroTerm D u - zeroTerm E u := by
  rw [eq_sub_iff_add_eq, ← zeroTerm_add (hD.sub hE) hE, sub_add_cancel]

theorem zeroTerm_translate (a : ℝ) (D : ℝ → ℝ) (u : ℝ) : zeroTerm (translate a D) u = exp a * zeroTerm D (u - a) := by
  simp only [zeroTerm, ← integral_const_mul, ← Complex.re_ofReal_mul, hat_translate, ← mul_assoc, Complex.ofReal_exp,
    ← Complex.exp_add, Complex.ofReal_sub]
  congr 1 with t
  ring_nf

theorem IsSmooth.abs_zeroTerm_le_integral (hD : IsSmooth D) (u : ℝ) :
    |zeroTerm D u| ≤ exp (u / 2) * ∫ t, ‖hat D t‖ ∂zeros := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hD.integrable_hat.norm.const_mul _) (.of_forall (norm_zeroKernel_le D u))

theorem IsSmooth.continuous_zeroTerm (hD : IsSmooth D) : Continuous (zeroTerm D) := by
  refine continuous_iff_continuousAt.2 fun u => continuousAt_of_dominated
    (.of_forall fun v => (hD.integrable_zeroKernel v).1) ?_ (hD.integrable_hat.norm.const_mul (exp ((u + 1) / 2)))
    (.of_forall fun t => by fun_prop)
  filter_upwards [eventually_le_nhds (lt_add_one u)] with v hv
  exact .of_forall fun t => (norm_zeroKernel_le D v t).trans (by gcongr)

theorem integrable_zeroKernel_mul (hD : IsSmooth D) (hE : Regular E) : Integrable
    (Function.uncurry fun u t : ℝ => (Complex.exp ((1 / 2 - t * Complex.I) * u) * hat D t).re * E u) (volume.prod zeros) := by
  have := hD.regular.continuous_hat.measurable
  have := hE.measurable
  refine ((hE.integrable_exp_const_mul (σ := 2⁻¹) (by norm_num)).norm.mul_prod hD.integrable_hat.norm).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
  grw [Function.uncurry, norm_mul, norm_zeroKernel_le, norm_mul, norm_of_nonneg (exp_nonneg _), mul_right_comm, div_eq_inv_mul]

theorem integrable_zeroTerm_mul (hD : IsSmooth D) (hE : Regular E) : Integrable fun u => zeroTerm D u * E u := by
  simp only [zeroTerm, ← integral_mul_const]
  exact (integrable_zeroKernel_mul hD hE).integral_prod_left

theorem integral_zeroTerm_mul (hD : IsSmooth D) (hE : Regular E) : ∫ u, zeroTerm D u * E u = 2 * polar D E := by
  simp only [zeroTerm, ← integral_mul_const]
  rw [integral_integral_swap (integrable_zeroKernel_mul hD hE), polar, mul_div_cancel₀ _ two_ne_zero]
  congr with t
  have eq : conj (hat E t) = transform E (1 / 2 - t * Complex.I) := by
    rw [hat, ← transform_conj]
    simp [Complex.conj_ofNat, sub_eq_add_neg]
  rw [eq, transform, ← integral_const_mul]
  refine Eq.trans ?_ (integral_re ((hE.integrable_mul_cexp (s := 1 / 2 - t * Complex.I) (by norm_num)).const_mul (hat D t)))
  congr with u
  rw [← Complex.re_mul_ofReal, RCLike.re_to_complex, mul_rotate, mul_assoc]

end FontaineMazurTheory.Weil
