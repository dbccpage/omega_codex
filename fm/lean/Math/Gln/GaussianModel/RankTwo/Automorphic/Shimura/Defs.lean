import Gln.GaussianModel.RankTwo.Automorphic.Shimura.TestFunctions
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.SmoothFunctions
import Gln.GaussianModel.RankTwo.Automorphic.Measure.SiegelFormula

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F]
open Matrix.GeneralLinearGroup (upperRightHom)

def wigner (Φ Ψ : Adele F → ℂ) (y : Fin 2 → Adele F) : ℂ := ∫ x, Φ (x + y 0) * conj (Ψ (x - y 0)) * psi (-(4 * y 1 * x))

def theta (Φ Ψ : Adele F → ℂ) (g : GA F) : ℂ := ∑' v, wigner Φ Ψ (vec v g)

def borelGL {R : Type} [CommRing R] (x : R) (t : Rˣ) : GL (Fin 2) R := upperRightHom x * diagonalGL t t⁻¹

@[simp] theorem coe_borelGL {R : Type} [CommRing R] (x : R) (t : Rˣ) : (borelGL x t).1 = !![t.1, x * t⁻¹.1; 0, t⁻¹.1] := by simp [borelGL]

@[simp] theorem det_borelGL {R : Type} [CommRing R] (x : R) (t : Rˣ) : (borelGL x t).det = 1 := by
  rw [borelGL, map_mul, det_upper]; simp

variable (F) in
@[ext] structure Tensor where
  φ : Vectors.Fn F
  Φ : Adele F → ℂ
  modular : IsModular φ
  test : Test Φ

namespace Tensor
variable (X Y : Tensor F)

@[simps] def act (x : Adele F) (t : Idele F) : Tensor F where
  φ := Vectors.rightBy (borelGL x t) X.φ
  Φ := chirp x t X.Φ
  modular γ d g := by simp [mul_assoc, X.modular γ d]
  test := X.test.chirp x t

def value : ℂ := X.φ 1 * ∑' a : F, X.Φ (algebraMap F _ a)

def const (t : Idele F) : ℂ := ∫ x in domain F, (X.act x t).value

def density (g : GA F) : ℂ := X.φ g * conj (Y.φ g) * theta X.Φ Y.Φ g

def pair : ℂ := ∫ g, X.density Y g ∂slLaw F

end Tensor

structure Fit (v : Place F) (X : Tensor F) : Prop where
  odd : ‖(2 : v.adicCompletion F)‖ = 1
  unramified : ‖ev v (different F).1‖ = 1
  smooth : Vectors.Smooth X.φ
  level : ∃ 𝔫 : Ideal (𝓞 F), ¬v.asIdeal ∣ 𝔫 ∧ ∀ k ∈ congruence 𝔫, Vectors.rightBy k X.φ = X.φ
  periodic (x u) : ‖u‖ ≤ 1 → X.Φ (x + adeleAt v u) = X.Φ x
  support (x) : 1 < ‖ev v x‖ → X.Φ x = 0

end Automorphic.Shimura
