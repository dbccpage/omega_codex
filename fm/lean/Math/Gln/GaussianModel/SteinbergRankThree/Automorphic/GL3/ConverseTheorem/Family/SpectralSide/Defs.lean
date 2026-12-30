import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.AdelicHypotheses

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}

structure IsArch (ψ : AddChar (Adele k) Circle) (f : G k n → ℂ) : Prop where
  smooth : IsSmooth f
  isLocal : IsLocal none f
  whittaker : ∀ u ∈ unipotent k n ∩ atPlaces n {none}, ∀ g, f (u * g) = generic ψ u * f g
  support (a : GL (Fin n) ℂ) : f (atInfinity a) ≠ 0 → atInfinity a ∈ supp k n 0

variable (k n) in
def iwahori (p₀ q : ℕ) : Set (G k n) := {g | g ∈ PrincipalCongruenceAdelic k n 1 ∧ (∀ i j, j ≤ i → IsMul p₀ ((g.1 - 1) i j)) ∧
  ∀ i j : Fin n, i.1 + 1 = n → IsMul q ((g.1 - 1) i j)}

def affine (ψ : AddChar (Adele k) Circle) (p₀ : ℕ) (g : G k n) : ℂ :=
  generic ψ g * ψ (principal k (p₀ : k)⁻¹ * ∑ i : Fin n with i.1 + 1 = n, ∑ j : Fin n with j.1 = 0, g i j)

open Classical in
def simple (ψ : AddChar (Adele k) Circle) (p₀ q : ℕ) (g : G k n) : ℂ :=
  if h : ∃ x : G k n × G k n, x.1 ∈ Uni k n ∧ x.2 ∈ iwahori k n p₀ q ∧ g = atInfinity (infPart g) * (x.1 * x.2)
  then generic ψ h.choose.1 * affine ψ p₀ h.choose.2 else 0

structure IsSeed (ψ : AddChar (Adele k) Circle) (f : G k n → ℂ) : Prop where
  whittaker : IsWhittaker ψ f
  smooth : IsSmooth f
  compact : CompactMod (Uni k n) f

end AutomorphicGLn.Family.Spectral
