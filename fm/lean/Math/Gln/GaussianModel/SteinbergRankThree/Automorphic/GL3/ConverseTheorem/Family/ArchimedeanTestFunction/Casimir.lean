import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {φ : G k n → ℂ}

namespace Calculus

def dualLetter (a : Fin n × Fin n × Bool) : Lie n := (if a.2.2 then 1 else -1 : ℝ) • letter (a.2.1, a.1, a.2.2)

theorem sum_trace_letter (X : Lie n) : ∑ a, (X * dualLetter a).trace.re • letter a = X := by
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (sum_letter X)
  obtain ⟨i, j, _ | _⟩ := a <;> simp [dualLetter, letter, Matrix.trace_mul_single]

theorem sum_trace_dualLetter (X : Lie n) : ∑ a, (letter a * X).trace.re • dualLetter a = X := by
  refine Eq.trans ?_ (sum_letter X)
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [dualLetter, letter, Matrix.trace_single_mul, Matrix.single_neg]

theorem casimir_eq (φ : G k n → ℂ) :
    casimir φ = ∑ a, derivs [letter a, dualLetter a] φ + (∑ i : Fin n, (n - 1 - 2 * i.1 : ℂ) ^ 2) • φ := by
  have (X Y : Lie n) (s : ℝ) : derivs [X, s • Y] φ = (s : ℂ) • derivs [X, Y] φ := by
    rw [derivs_cons, derivs_smul_cons, derivs_smul]; rfl
  simp only [dualLetter, this]
  simp [casimir, Fintype.sum_prod_type, letter, sub_eq_add_neg]

end Calculus
open Calculus

theorem casimir_right (h : IsSmooth φ) (a : G k n) : casimir (right a φ) = right a (casimir φ) := by
  have expand (b) : dualLetter b = ∑ c, (conjLie a (letter c) * dualLetter b).trace.re • conjLie a (dualLetter c) := by
    have := congrArg (conjLie a) (sum_trace_dualLetter ((infPart a).1 * dualLetter b * (infPart a)⁻¹.1))
    simpa only [conjLie, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, Units.inv_mul, mul_one,
      Units.inv_mul_cancel_left, Matrix.trace_mul_comm (infPart a)⁻¹.1] using this.symm
  have : ∑ c, derivs [conjLie a (letter c), conjLie a (dualLetter c)] φ = ∑ b, derivs [letter b, dualLetter b] φ := by
    conv_lhs => enter [2, c]; rw [← sum_trace_letter (conjLie a (letter c)), derivs_sum_cons h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_rhs => rw [derivs_cons, expand b, derivs_sum_cons h, derivs_sum fun _ _ => h.derivs _]
    simp only [derivs_smul_cons, derivs_smul]
    rfl
  rw [casimir_eq, casimir_eq, ← this]
  ext g
  simp [derivs_right, right]

end AutomorphicGLn.Family
