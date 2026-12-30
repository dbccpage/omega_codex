import Gln.Reciprocity.FontaineMazur.WeilPairing.RegularFunctions

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Weil

variable {C a b : ℝ} {D E : ℝ → ℝ} {s : ℂ}

private theorem norm_integrand (D : ℝ → ℝ) (s : ℂ) (u : ℝ) :
    ‖D u * Complex.exp (s * u)‖ = exp (s.re * u) * |D u| := by
  simp [Complex.norm_exp, mul_comm]

private theorem re_line (t u : ℝ) : (1 / 2 + t * Complex.I).re * u = u / 2 := by
  simp [div_eq_inv_mul]

theorem Regular.integrable_mul_cexp (hD : Regular D) (hs : s.re ∈ Ioo (-(1 / 2)) (3 / 2)) :
    Integrable fun u : ℝ => D u * Complex.exp (s * u) :=
  have := hD.measurable
  (hD.abs.integrable_exp_const_mul hs).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun u => (norm_integrand D s u).le)

theorem transform_add (hD : Regular D) (hE : Regular E) (hs : s.re ∈ Ioo (-(1 / 2)) (3 / 2)) :
    transform (D + E) s = transform D s + transform E s := by
  simpa [transform, add_mul] using integral_add (hD.integrable_mul_cexp hs) (hE.integrable_mul_cexp hs)

theorem transform_smul (c : ℝ) (D : ℝ → ℝ) (s : ℂ) : transform (c • D) s = c * transform D s := by
  simp [transform, mul_assoc, integral_const_mul]

theorem transform_translate (a : ℝ) (D : ℝ → ℝ) (s : ℂ) :
    transform (translate a D) s = Complex.exp (s * a) * transform D s := by
  rw [transform, transform, ← integral_const_mul, ← integral_add_left_eq_self _ a]
  simp [mul_add, Complex.exp_add, mul_left_comm]

theorem transform_reflect (D : ℝ → ℝ) (s : ℂ) : transform (reflect D) s = transform D (1 - s) := by
  rw [transform, transform, ← integral_neg_eq_self]
  congr 1; ext u
  simp only [reflect, neg_neg]
  push_cast
  rw [mul_right_comm, ← Complex.exp_add]; ring_nf

theorem transform_conj (D : ℝ → ℝ) (s : ℂ) : transform D (conj s) = conj (transform D s) := by
  simp [transform, ← integral_conj, ← Complex.exp_conj]

theorem transform_at_zero (D : ℝ → ℝ) : transform D 0 = deg D := by
  simp [transform, deg, ← integral_complex_ofReal]

theorem transform_at_one (D : ℝ → ℝ) : transform D 1 = wt D := by
  simp [transform, wt, ← integral_complex_ofReal, mul_comm]

theorem transform_block (h : a ≤ b) (hs : s ≠ 0) :
    transform (block a b) s = (Complex.exp (s * b) - Complex.exp (s * a)) / s := by
  rw [← integral_exp_mul_complex hs, intervalIntegral.integral_of_le h, ← integral_indicator measurableSet_Ioc,
    transform]
  congr 1; ext u
  by_cases hu : u ∈ Ioc a b <;> simp [block, hu]

@[simp] theorem hat_zero (t : ℝ) : hat 0 t = 0 := by
  simp [hat, transform]

theorem hat_add (hD : Regular D) (hE : Regular E) (t : ℝ) : hat (D + E) t = hat D t + hat E t :=
  transform_add hD hE (by norm_num)

@[simp] theorem hat_smul (c : ℝ) (D : ℝ → ℝ) (t : ℝ) : hat (c • D) t = c * hat D t :=
  transform_smul ..

@[simp] theorem hat_neg (D : ℝ → ℝ) (t : ℝ) : hat (-D) t = -hat D t := by
  simpa using hat_smul (-1) D t

theorem hat_sub (hD : Regular D) (hE : Regular E) (t : ℝ) : hat (D - E) t = hat D t - hat E t := by
  simp [sub_eq_add_neg, hat_add hD hE.neg]

theorem hat_translate (a : ℝ) (D : ℝ → ℝ) (t : ℝ) :
    hat (translate a D) t = Complex.exp ((1 / 2 + t * Complex.I) * a) * hat D t :=
  transform_translate ..

theorem hat_reflect (D : ℝ → ℝ) (t : ℝ) : hat (reflect D) t = conj (hat D t) := by
  rw [hat, hat, transform_reflect, ← transform_conj]
  congr 1
  apply Complex.ext <;> norm_num

theorem Regular.continuous_hat (hD : Regular D) : Continuous (hat D) :=
  continuous_of_dominated (fun t => (hD.integrable_mul_cexp (by norm_num)).1)
    (fun t => .of_forall fun u => by rw [norm_integrand, re_line]; rfl) hD.abs.integrable_exp_half_mul
    (.of_forall fun u => by fun_prop)

theorem norm_hat_le (D : ℝ → ℝ) (t : ℝ) : ‖hat D t‖ ≤ ∫ u, exp (u / 2) * |D u| :=
  (norm_integral_le_integral_norm _).trans (by simp only [norm_integrand, re_line, le_rfl])

theorem RegularBy.integral_exp_half_mul_le (hD : RegularBy C D) : ∫ u, exp (u / 2) * |D u| ≤ 2 * C := by
  refine (integral_mono hD.regular.abs.integrable_exp_half_mul (integrable_exp_neg_abs.const_mul C) fun u => ?_).trans ?_
  · simpa using hD.abs_exp_half_mul_le u
  · rw [integral_const_mul, integral_exp_neg_abs, mul_comm]

theorem Regular.abs_mul_norm_hat_le (hD : Regular D) (hV : VariationLE C fun u => exp (u / 2) * D u) (t : ℝ) :
    |t| * ‖hat D t‖ ≤ 2 * C := by
  have hC := hV.nonneg
  rcases eq_or_ne t 0 with rfl | ht
  · simpa
  have ht' : (t : ℂ) ≠ 0 := mod_cast ht
  have h1 : hat (exp (π / t / 2) • translate (-(π / t)) D - D) t = -2 * hat D t := by
    rw [hat_sub ((hD.translate _).smul _) hD, hat_smul, hat_translate, ← mul_assoc, Complex.ofReal_exp,
      ← Complex.exp_add, show ((π / t / 2 : ℝ) : ℂ) + (1 / 2 + t * Complex.I) * (-(π / t) : ℝ) = -(π * Complex.I) by
        push_cast; field_simp; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have h2 : ‖-2 * hat D t‖ ≤ C * |π / t| := by
    refine h1 ▸ (norm_hat_le ..).trans (le_of_eq_of_le ?_ (hV.integral_abs_sub_le (π / t)))
    congr 1; ext u
    conv_lhs => rw [← abs_exp (u / 2), ← abs_mul]
    simp only [Pi.sub_apply, Pi.smul_apply, translate_apply, smul_eq_mul, sub_neg_eq_add, add_div, exp_add]
    ring_nf
  rw [abs_div, abs_of_pos pi_pos, ← mul_div_assoc, le_div_iff₀ (abs_pos.2 ht)] at h2
  simp only [norm_mul, norm_neg, Complex.norm_ofNat] at h2
  nlinarith [pi_le_four]

theorem RegularBy.norm_hat_le (hD : RegularBy C D) (t : ℝ) : ‖hat D t‖ ≤ 4 * C / (1 + |t|) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [hD.regular.abs_mul_norm_hat_le hD.variation t, Weil.norm_hat_le D t, hD.integral_exp_half_mul_le]

end FontaineMazurTheory.Weil
