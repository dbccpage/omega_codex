import Gln.Motives.AbelianVarieties.Weights.NumberField.AbelSummation

noncomputable section
namespace AbelianMotives.ModelBaseHypothesis.TraceSum
open Weights.Field Filter Asymptotics

section
open Finset

theorem root_real {a : ℕ → ℝ} {w C : ℕ} {r : ℝ}
    (h : (fun N : ℕ => (∑ p ∈ Nat.primesLE N, a p * Real.log p) - r * (N : ℝ) ^ (w / 2 + 1) / ((w / 2 : ℕ) + 1))
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (w / 2 + 1 / 2 : ℝ) * Real.log N ^ C) : Root fun N =>
    ∑ p ∈ Nat.primesLE N, a p * (Real.log p / (p : ℝ) ^ (w / 2 : ℝ) : ℝ) - (if Even w then r else 0 : ℝ) * (N : ℂ) := by
  set r' := if Even w then r else 0 with hr
  have small (k : ℕ) (hk : (k : ℝ) ≤ w / 2 + 1 / 2) :
      (fun N : ℕ => (N : ℝ) ^ k) =O[atTop] fun N : ℕ => (N : ℝ) ^ (w / 2 + 1 / 2 : ℝ) * Real.log N ^ C := by
    refine .of_norm_eventuallyLE ?_
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
      eventually_ge_atTop 1] with N (hN : 1 ≤ Real.log N) N1
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (mod_cast N1) hk).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN))
  have main : (fun N : ℕ => r * (N : ℝ) ^ (w / 2 + 1) / ((w / 2 : ℕ) + 1) - r' * ∑ m ∈ Ioc 0 N, (m : ℝ) ^ (w / 2 : ℝ))
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (w / 2 + 1 / 2 : ℝ) * Real.log N ^ C := by
    obtain ⟨k, rfl | rfl⟩ := w.even_or_odd'
    · refine (((IsBigO.of_norm_le (power_sum k)).trans (small k (by push_cast; linarith))).const_mul_left r).congr_left fun N => ?_
      simp [hr]
      ring
    · refine ((small (k + 1) (by push_cast; linarith)).const_mul_left (r / (k + 1))).congr_left fun N => ?_
      simp [hr, show (2 * k + 1) / 2 = k by omega]
      ring
  refine (root_div (θ := w / 2) (C := C) (c := fun m => (if m.Prime then a m * Real.log m else 0) - r' * (m : ℝ) ^ (w / 2 : ℝ))
    (by positivity) ((h.add main).congr_left fun N => ?_)).congr (.of_forall fun N => ?_)
  · rw [sum_sub_distrib, ← mul_sum, primesLE_eq, sum_filter]
    ring
  · rw [sum_congr rfl (g := fun m : ℕ => (if m.Prime then a m * (Real.log m / (m : ℝ) ^ (w / 2 : ℝ)) else 0) - r') fun m hm => by
      have := (mem_Ioc.1 hm).1
      split_ifs <;> field_simp
      ring]
    rw [sum_sub_distrib, ← sum_filter, ← primesLE_eq]
    simp [mul_comm]

theorem root_complex {b : ℕ → ℂ} {w C m : ℕ}
    (h : (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, b p * Real.log p) - m * (x : ℂ) ^ (w / 2 + 1) / ((w / 2 : ℕ) + 1))
      =O[atTop] fun x : ℝ => x ^ (w / 2 + 1 / 2 : ℝ) * Real.log x ^ C) : Root fun N =>
    ∑ p ∈ Nat.primesLE N, b p * (Real.log p / (p : ℝ) ^ (w / 2 : ℝ) : ℝ) - (if Even w then m else 0 : ℕ) * (N : ℂ) := by
  replace h := h.comp_tendsto tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, Nat.floor_natCast] at h
  have cast (N : ℕ) : (m * ((N : ℝ) : ℂ) ^ (w / 2 + 1) / ((w / 2 : ℕ) + 1) : ℂ) =
      (m * (N : ℝ) ^ (w / 2 + 1) / ((w / 2 : ℕ) + 1) : ℝ) := by
    generalize w / 2 = k
    push_cast
    rfl
  simp only [cast] at h
  have re := root_real (a := fun p => (b p).re) (w := w) (C := C) (r := m)
    ((IsBigO.of_norm_le fun N => ?_).trans h.norm_left)
  have im := root_real (a := fun p => (b p).im) (w := w) (C := C) (r := 0)
    ((IsBigO.of_norm_le fun N => ?_).trans h.norm_left)
  · refine (re.add (im.const_mul Complex.I)).congr (.of_forall fun N => ?_)
    have : ∑ p ∈ Nat.primesLE N, b p * (Real.log p / (p : ℝ) ^ (w / 2 : ℝ) : ℝ) =
        ∑ p ∈ Nat.primesLE N, ((b p).re : ℂ) * (Real.log p / (p : ℝ) ^ (w / 2 : ℝ) : ℝ) +
        Complex.I * ∑ p ∈ Nat.primesLE N, ((b p).im : ℂ) * (Real.log p / (p : ℝ) ^ (w / 2 : ℝ) : ℝ) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im]
    have e : ((if Even w then (m : ℝ) else 0 : ℝ) : ℂ) = (if Even w then m else 0 : ℕ) := by split_ifs <;> simp
    rw [this, e, ite_self, Complex.ofReal_zero]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    ring
  · refine le_of_eq_of_le ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.ofReal_im, Complex.im_sum, Real.norm_eq_abs]
    simp only [Complex.im_mul_ofReal, zero_mul, zero_div]
  · refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_sum, Real.norm_eq_abs]
    simp only [Complex.re_mul_ofReal]
end

end AbelianMotives.ModelBaseHypothesis.TraceSum
