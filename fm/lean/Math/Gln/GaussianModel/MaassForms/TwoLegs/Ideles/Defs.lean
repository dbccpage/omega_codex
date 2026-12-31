import Gln.GaussianModel.MaassForms.Line.Plane
import Gln.GaussianModel.Foundations.Ideles.Main

noncomputable section
namespace Maass.Legs
open Line Matrix
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] (Q : Quadratic ℓ E) (F : Type) [Field F] [NumberField F]

structure AutomorphicFormDictionary where
  z : F
  root : z ^ 2 = Q.tr * z - Q.nm
  finrank : Module.finrank ℚ F = 2
  imaginary : Q.tr ^ 2 < 4 * Q.nm

namespace AutomorphicFormDictionary
variable {R S : Type} [CommRing R] [CommRing S]

def times (u : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R := !![u 0, -(Q.nm * u 1); u 1, u 0 - Q.tr * u 1]

theorem det_times (u : Fin 2 → R) : (times Q u).det = u 0 ^ 2 - Q.tr * u 0 * u 1 + Q.nm * u 1 ^ 2 := by simp [times]; ring
theorem times_mulVec (u v : Fin 2 → R) : times Q u *ᵥ v = ![u 0 * v 0 - Q.nm * u 1 * v 1, u 1 * v 0 + u 0 * v 1 - Q.tr * u 1 * v 1] := by
  ext i; fin_cases i <;> simp [times, vecHead, vecTail] <;> ring
@[simp] theorem times_first (u : Fin 2 → R) : times Q u *ᵥ ![1, 0] = u := by ext i; fin_cases i <;> simp [times]
@[simp] theorem times_one : times Q ![(1 : R), 0] = 1 := by simp [times, one_fin_two]
@[simp] theorem times_zero : times Q (0 : Fin 2 → R) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [times]
theorem times_add (u v : Fin 2 → R) : times Q (u + v) = times Q u + times Q v := by ext i j; fin_cases i <;> fin_cases j <;> simp [times] <;> ring
theorem times_mul (u v : Fin 2 → R) : times Q (times Q u *ᵥ v) = times Q u * times Q v := by
  rw [times_mulVec]; ext i j; fin_cases i <;> fin_cases j <;> simp [times] <;> ring
theorem map_times (f : R →+* S) (u) : (times Q u).map f = times Q (f ∘ u) := by ext i j; fin_cases i <;> fin_cases j <;> simp [times]
theorem commute_times (u : Fin 2 → R) : Commute (times Q u) (Q.matrix R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [times, Quadratic.matrix] <;> ring

theorem eq_times {m : Matrix (Fin 2) (Fin 2) R} (h : Commute m (Q.matrix R)) : times Q (m *ᵥ ![1, 0]) = m := by
  have a := congrFun₂ h.eq 0 0
  have b := congrFun₂ h.eq 1 0
  simp only [Matrix.mul_apply] at a b
  simp [Quadratic.matrix] at a b
  ext i j; fin_cases i <;> fin_cases j <;> simp [times, mulVec, vecHead, vecTail]
  · linear_combination a
  · linear_combination b

@[fun_prop] theorem continuous_times [TopologicalSpace R] [IsTopologicalRing R] : Continuous (times Q (R := R)) := by unfold times; fun_prop

end AutomorphicFormDictionary

def Generates : Prop := ∀ (a b : ℚ) (m n : ℤ), 2 * a - Q.tr * b = m → a ^ 2 - Q.tr * a * b + Q.nm * b ^ 2 = n → ∃ i j : ℤ, a = i ∧ b = j

end Maass.Legs
