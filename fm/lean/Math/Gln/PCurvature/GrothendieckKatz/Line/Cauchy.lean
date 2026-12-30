import Gln.PCurvature.GrothendieckKatz.Line.Defs

noncomputable section

open Polynomial
open scoped PowerSeries
open scoped Matrix

namespace GrothendieckKatz

variable {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Cauchy

def taylorCoeff (a : Matrix ι ι R⟦X⟧) : ℕ → Matrix ι ι R
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : ℚ)⁻¹ •
      ∑ m : Fin (n + 1), taylorCoeff a m * a.map (PowerSeries.coeff (n - m))

theorem succ_smul_taylorCoeff (a : Matrix ι ι R⟦X⟧) (n : ℕ) : (n + 1) • taylorCoeff a (n + 1) =
    ∑ m ∈ Finset.range (n + 1), taylorCoeff a m * a.map (PowerSeries.coeff (n - m)) := by
  rw [taylorCoeff, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity), Finset.sum_range]

def solution (a : Matrix ι ι R⟦X⟧) : Matrix ι ι R⟦X⟧ :=
  Matrix.of fun i j => PowerSeries.mk fun n => taylorCoeff a n i j

theorem constantCoeff_solution (a : Matrix ι ι R⟦X⟧) :
    (solution a).map PowerSeries.constantCoeff = 1 := by
  ext i j
  simp [solution, taylorCoeff]

theorem derivative_solution (a : Matrix ι ι R⟦X⟧) :
    (solution a).map (PowerSeries.derivative (R := R)) = solution a * a := by
  ext i j n
  have h := congrFun₂ (succ_smul_taylorCoeff a n) i j
  rw [Matrix.smul_apply, nsmul_eq_mul', Nat.cast_succ, Matrix.sum_apply] at h
  simp only [solution, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_derivative,
    PowerSeries.coeff_mk, h, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_comm

omit [Algebra ℚ R] [DecidableEq ι] in
theorem derivative_vecMul (w : ι → R⟦X⟧) (Z : Matrix ι ι R⟦X⟧) :
    PowerSeries.derivative (R := R) ∘ (w ᵥ* Z) =
      w ᵥ* Z.map (PowerSeries.derivative (R := R)) +
        (PowerSeries.derivative (R := R) ∘ w) ᵥ* Z := by
  funext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_add_distrib, mul_comm]

end Cauchy

theorem exists_fundamental_series (a : Matrix ι ι R⟦X⟧) :
    ∃ Z : Matrix ι ι R⟦X⟧, IsUnit Z.det ∧ Z.map (PowerSeries.derivative (R := R)) = Z * a := by
  refine ⟨Cauchy.solution a, ?_, Cauchy.derivative_solution a⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply,
    Cauchy.constantCoeff_solution, Matrix.det_one]
  exact isUnit_one

theorem exists_constants {a Z : Matrix ι ι R⟦X⟧} (hdet : IsUnit Z.det)
    (hZ : Z.map (PowerSeries.derivative (R := R)) = Z * a) {z : ι → R⟦X⟧}
    (hz : PowerSeries.derivative (R := R) ∘ z = z ᵥ* a) :
    ∃ c : ι → R, z = (PowerSeries.C ∘ c) ᵥ* Z := by
  have : IsAddTorsionFree R := .of_module_rat R
  obtain ⟨w, rfl⟩ : ∃ w, w ᵥ* Z = z := ⟨z ᵥ* Z⁻¹, by simp [Z.nonsing_inv_mul hdet]⟩
  rw [Cauchy.derivative_vecMul, hZ, Matrix.vecMul_vecMul, add_eq_left] at hz
  have hw : PowerSeries.derivative (R := R) ∘ w = 0 := by
    simpa only [Matrix.vecMul_vecMul, Z.mul_nonsing_inv hdet, Matrix.vecMul_one,
      Matrix.zero_vecMul] using congrArg (· ᵥ* Z⁻¹) hz
  refine ⟨PowerSeries.constantCoeff ∘ w, congrArg (· ᵥ* Z) (funext fun i => ?_)⟩
  exact PowerSeries.derivative.ext (by simpa using congrFun hw i) (by simp)

end GrothendieckKatz
