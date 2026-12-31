import Gln.GaussianModel.Foundations.Zeros.EulerProduct.IntegratedFormula

noncomputable section
namespace GaussianFoundations.Zeros
open Complex Filter Topology Set MeasureTheory LFun

variable {d : ℝ} {m : ℂ} {n n' : ℝ → ℂ}

namespace LFun

theorem Sparse.summable_sq (h : Sparse n) (s : ℂ) : Summable fun γ : ℝ => n γ / (s - 1 / 2 - γ * I) ^ 2 :=
  (h.summable_mul small_sq (up s)).neg.congr fun γ => by
    rw [show (up s - γ) ^ 2 = -(s - 1 / 2 - γ * I) ^ 2 by unfold up; linear_combination ((s - 1 / 2) ^ 2 + γ ^ 2) * I_sq,
      inv_neg, mul_neg, neg_neg, ← div_eq_mul_inv]

theorem Sparse.add (h : Sparse n) (h' : Sparse n') : Sparse fun γ => n γ + n' γ :=
  ⟨fun T => ((h.finite T).union (h'.finite T)).subset (by grind),
    (h.summable.add h'.summable).of_nonneg_of_le (fun _ => by positivity) fun γ => by grw [norm_add_le, add_div]⟩

theorem Sparse.smul (h : Sparse n) (c : ℂ) : Sparse fun γ => c * n γ :=
  ⟨fun T => (h.finite T).subset (by grind), by simpa only [norm_mul, mul_div_assoc] using h.summable.mul_left ‖c‖⟩

theorem Sparse.shift (h : Sparse n) (τ : ℝ) : Sparse fun γ => n (γ - τ) := by
  refine ⟨fun T => ((h.finite (T + |τ|)).preimage (sub_left_injective (b := τ)).injOn).subset fun γ hγ =>
    ⟨by grw [abs_sub, hγ.1], hγ.2⟩, ?_⟩
  refine ((h.summable.comp_injective (sub_left_injective (b := τ))).mul_right (2 + 2 * τ ^ 2)).of_nonneg_of_le
    (fun _ => by positivity) fun γ => ?_
  rw [Function.comp, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  gcongr
  nlinarith [sq_nonneg (γ + τ), sq_nonneg (γ * τ)]

theorem Formula.lSeriesSummable {a} (h : Formula a d m n) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun k => ArithmeticFunction.vonMangoldt k * Real.log k * a (Real.log k)) s :=
  logMul_logMul a ▸ LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using abscissa_lt h.bound hs)

end LFun

end GaussianFoundations.Zeros
