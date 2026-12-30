import Gln.GaussianModel.RankTwo.BaseField.Covers.Frobenius
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.SchurOrthogonality

namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Zeros Filter Topology Set

def BoundedSquares (b : RayPrime → ℝ) : Prop := ∃ C, ∀ᶠ P in atTop, ∑ p ∈ primesIn 1 P, Real.log p / p * b p ^ 2 ≤ C

structure Tight (b : RayPrime → ℝ) : Prop where
  bounded : BoundedSquares b
  square : ∃ Λ m, 4 / 9 < m ∧ ∃ᶠ P in atTop, m ≤ ∑ p ∈ primesIn 1 P with |b p| ≤ Λ, Real.log p / p * b p ^ 2

def Cancels (c : RayPrime → ℂ) : Prop := ∀ η ∈ Ioc (0 : ℝ) 1, Tendsto (fun P => ∑ p ∈ primesIn η P, c p) atTop (𝓝 0)

variable {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Integers.Theta L)

variable {Θ} in
structure AreClasses {Z : Flow} (N : Cover Θ Z) (Fr : RayPrime → Z) : Prop extends base : N.AreClasses Fr where
  lie : Z.Lie
  real (t) : N.leg (t, 0) = Z.real t
  main (x) : N.leg x = N.leg (x.1, x.2.1, 0)

def CorrelatesWithTrace (a : RayPrime → ℂ) : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (Fr : _) (σ : URep Z), AreClasses N Fr ∧ σ.Irreducible ∧ σ.dim ≤ 2 ∧
  ¬Cancels fun p => (Real.log p / p : ℝ) * a p * σ.char (Fr p)

def Opposite (a : RayPrime → ℂ) : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (Fr : _) (σ : URep Z), Z.Lie ∧ N.AreClasses Fr ∧ σ.Irreducible ∧ σ.dim = 2 ∧
  Tendsto (fun P => ∑ p ∈ primesIn 1 P, Real.log p / p * ‖a p + σ.char (Fr p)‖ ^ 2) atTop (𝓝 0)

end RankTwoForms.Arithmetic
