import Mathlib.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false

open Complex
open scoped ContDiff

noncomputable section
namespace MainClauses.ArithmeticGeometry.Congruence.Half

def D (v : ℂ) (G : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ G z v

theorem DD {G : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ G z) (v : ℂ) : D v (D v G) z = fderiv ℝ (fderiv ℝ G) z v v := by
  have d : DifferentiableAt ℝ (fderiv ℝ G) z := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply d (differentiableAt_const _)]
  simp

theorem lap_eq {G : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ G z) : Laplacian.laplacian G z = D 1 (D 1 G) z + D I (D I G) z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, DD h, DD h]
  simp [iteratedFDeriv_two_apply]

end MainClauses.ArithmeticGeometry.Congruence.Half
