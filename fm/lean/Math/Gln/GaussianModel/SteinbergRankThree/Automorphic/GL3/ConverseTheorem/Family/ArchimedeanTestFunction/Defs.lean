import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.AdelicHypotheses

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic Complex

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def casimir (φ : G k n → ℂ) : G k n → ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, (derivs [.single i j 1, .single j i 1] φ - derivs [.single i j I, .single j i I] φ) +
    (∑ i : Fin n, (n - 1 - 2 * i.1 : ℂ) ^ 2) • φ

def topSq (n H : ℕ) : ℕ := ∑ i : Fin n, (H * (i.1 + 1)) ^ 2

def box (H : ℕ) (φ : G k n → ℂ) : G k n → ℂ := (2 * H : ℂ)⁻¹ • ((topSq n H : ℂ) • φ - casimir φ)

def IsWeight (H : ℕ) (l : Fin n → ℤ) : Prop :=
  (∃ σ : Equiv.Perm (Fin n), ∀ i, l i = H * ((σ i).1 + 1)) ∨ ∑ i, l i ^ 2 + H ≤ topSq n H

def circleDiag : (Fin n → Circle) →* GL (Fin n) ℂ :=
  ((Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom.comp (Circle.coeHom.compLeft (Fin n))).toHomUnits

def Omits (l : Fin n → ℤ) (φ : G k n → ℂ) : Prop := ∃ (s : Finset (Fin n → Circle)) (c : (Fin n → Circle) → ℂ),
  ∑ t ∈ s, c t * ∏ i, (t i : ℂ) ^ l i = 1 ∧ ∀ κ : GL (Fin n) ℂ, κ.1 ∈ Matrix.unitaryGroup (Fin n) ℂ →
    ∑ t ∈ s, c t • right (atInfinity (circleDiag t * κ)) φ = 0

structure IsGround (ψ : AddChar (Adele k) Circle) (H : ℕ) (f : G k n → ℂ) : Prop where
  smooth : IsSmooth f
  isLocal : IsLocal none f
  whittaker : ∀ u ∈ Uni k n, ∀ g, f (u * g) = generic ψ (atInfinity (infPart u) : G k n) * f g
  real : Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) f
  support (g) : f g ≠ 0 → atInfinity (infPart g) ∈ supp k n 0
  integral : ∫ x : Fin n → ℝ,
    f (torus fun i => realUnit k (x i) 1) * (∏ i, Real.exp (x i) ^ (2 * i.1 + 1 - n : ℤ) : ℝ) = 1
  omits (l) : ¬IsWeight H l → Omits l f

end AutomorphicGLn.Family
