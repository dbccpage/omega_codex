import Gln.GaussianModel.Foundations.Zeros.EulerProduct.FactorLogarithms
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.ProductOverZeros

noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology Set ComplexConjugate

def up (s : ℂ) : ℂ := -I * (s - 1 / 2)

variable {a n : ℝ → ℂ} {d : ℝ} {m s : ℂ}

theorem up_im (h : s.re ≠ 1 / 2) : (up s).im ≠ 0 := by
  contrapose! h; simp [up] at h; linarith

theorem up_im' (h : 1 < s.re) : (up s).im ≠ 0 := up_im (by linarith)

theorem hasDerivAt_up (s : ℂ) : HasDerivAt up (-I) s :=
  (((hasDerivAt_id' s).sub_const _).const_mul _).congr_deriv (mul_one _)

@[fun_prop] theorem analyticAt_up : AnalyticAt ℂ up s := by unfold up; fun_prop

structure Formula (a : ℝ → ℂ) (d : ℝ) (m : ℂ) (n : ℝ → ℂ) : Prop where
  sparse : Sparse n
  measurable : Measurable a
  bound (ξ) : ‖a ξ‖ ≤ d
  eq (s : ℂ) : 1 < s.re → ∑' γ : ℝ, n γ / (s - 1 / 2 - γ * I) ^ 2 = m * (1 / s ^ 2 + 1 / (s - 1) ^ 2) -
    LSeries (fun k => ArithmeticFunction.vonMangoldt k * Real.log k * a (Real.log k)) s - arch k2 a s

theorem exists_const {f g f' : ℂ → ℂ} (hf : ∀ s, 1 < s.re → HasDerivAt f (f' s) s)
    (hg : ∀ s, 1 < s.re → HasDerivAt g (f' s) s) : ∃ c, ∀ s, 1 < s.re → f s = g s + c :=
  (isOpen_re 1).exists_eq_add_of_deriv_eq (convex_halfSpace_re_gt 1).isPreconnected
    (fun s h => (hf s h).differentiableAt.differentiableWithinAt)
    (fun s h => (hg s h).differentiableAt.differentiableWithinAt) fun s h => (hf s h).deriv.trans (hg s h).deriv.symm

theorem slit (hs : 1 < s.re) : s ∈ slitPlane ∧ s - 1 ∈ slitPlane := ⟨.inl (by linarith), .inl (by simpa)⟩

theorem Formula.first (h : Formula a d m n) : ∃ B, ∀ s, 1 < s.re → poles n (up s) * -I =
    m * (s⁻¹ + (s - 1)⁻¹) - LSeries (LSeries.logMul (logCoeff a)) s + arch k1 a s + B := by
  refine exists_const (f' := fun s => -∑' γ : ℝ, n γ / (s - 1 / 2 - γ * I) ^ 2) (fun s hs => ?_) fun s hs => ?_
  · refine (((h.sparse.hasDerivAt_poles (up_im' hs)).comp s (hasDerivAt_up s)).mul_const _).congr_deriv ?_
    rw [mul_assoc, neg_mul_neg, I_mul_I, mul_neg_one]
    congr 2; ext γ
    rw [show (up s - γ) ^ 2 = -(s - 1 / 2 - γ * I) ^ 2 by unfold up; linear_combination ((s - 1 / 2) ^ 2 + γ ^ 2) * I_sq,
      neg_div_neg_eq, mul_one_div]
  · have h1 := ((hasDerivAt_id' s).fun_inv (slitPlane_ne_zero (slit hs).1)).fun_add
      (((hasDerivAt_id' s).sub_const 1).fun_inv (slitPlane_ne_zero (slit hs).2))
    have h2 := LSeries_hasDerivAt (f := LSeries.logMul (logCoeff a)) (s := s) (by simpa using abscissa_lt h.bound hs)
    refine (((h1.const_mul m).fun_sub h2).fun_add (hasDerivAt_archimedean_k1 h.measurable h.bound (by linarith))).congr_deriv ?_
    rw [h.eq s hs, logMul_logMul]; ring

theorem Formula.second (h : Formula a d m n) : ∃ B A, ∀ s, 1 < s.re → logProd n (up s) =
    m * (log s + log (s - 1)) + LSeries (logCoeff a) s + arch k0 a s + B * s + A := by
  obtain ⟨B, hB⟩ := h.first
  refine ⟨B, exists_const (fun s hs => (h.sparse.hasDerivAt_logProd (up_im' hs)).comp s (hasDerivAt_up s)) fun s hs => ?_⟩
  have h1 := ((hasDerivAt_id' s).clog (slit hs).1).fun_add (((hasDerivAt_id' s).sub_const 1).clog (slit hs).2)
  refine ((((h1.const_mul m).fun_add (LSeries_hasDerivAt (abscissa_lt h.bound hs))).fun_add
    (hasDerivAt_archimedean_k0 h.measurable h.bound (by linarith))).fun_add ((hasDerivAt_id' s).const_mul B)).congr_deriv ?_
  rw [hB s hs]; ring

theorem Formula.differentiableOn_arch (h : Formula a d m n) : DifferentiableOn ℂ (arch k0 a) {s | 0 < s.re} :=
  fun _ hs => (hasDerivAt_archimedean_k0 h.measurable h.bound hs).differentiableAt.differentiableWithinAt

end GaussianFoundations.Zeros.LFun
