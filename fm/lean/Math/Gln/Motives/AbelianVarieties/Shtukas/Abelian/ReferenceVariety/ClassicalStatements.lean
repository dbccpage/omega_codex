import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Polynomial Filter Finset

open Classical in
def DensityLE (A : Set ℕ) (ε : ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, (#{p ∈ Nat.primesLE x | p ∈ A} : ℝ) ≤ ε * #(Nat.primesLE x)

def Slopes (p f : ℕ) (P : ℤ[X]) : Prop :=
  ∀ v : AlgebraicPrime, v.p = p → ∀ a : Qbar, aeval a P = 0 → v.abs a = 1 ∨ v.abs a = ((p : ℝ) ^ f)⁻¹

variable (ℓ : ℕ) [Fact ℓ.Prime]

def OrdinaryTheorem : Prop := ∀ V : WeightOne ℓ, ∃ ε > 0, ¬ DensityLE
  {p | ∃ (v : AlgebraicPrime) (σ : V.H) (P : ℤ[X]), v.p = p ∧ v.IsFrob σ ∧ (V.ρ σ).charpoly = P.map (Int.castRingHom _) ∧
    Slopes p 1 P} ε

variable {ℓ} in
structure Separated {d : ℕ} (F : Matrix (Fin d) (Fin d) ℚ_[ℓ]) (P : ℤ[X]) (r : ℝ) : Prop where
  monic : P.Monic
  separable : (P.map (Int.castRingHom ℚ)).Separable
  minpoly : minpoly ℚ_[ℓ] F = P.map (Int.castRingHom _)
  apart (z w : ℂ) : aeval z P = 0 → aeval w P = 0 → z ≠ w → r ≤ ‖z - w‖

def SeparatedTheorem : Prop := ∀ V : WeightOne ℓ, V.Connected → ∀ ε > 0, ∃ c > 0, DensityLE
  {p | ∃ (v : AlgebraicPrime) (σ : V.H), v.p = p ∧ v.IsFrob σ ∧ ∀ P, ¬ Separated (V.ρ σ) P (c * √p)} ε

structure Rational {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (v : AlgebraicPrime) (y : Fin m → Qbar) : Prop where
  prime : v.p.Prime
  on : ∀ f ∈ I, MvPolynomial.aeval y f = 0
  near : ∃ n : Fin m → ℤ, Near v.abs y fun k => n k

def Approximation : Prop := ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)), Algebra.Smooth ℚ (MvPolynomial (Fin m) ℚ ⧸ I) →
  (I.map (MvPolynomial.map (algebraMap ℚ Qbar))).IsPrime →
  ∃ b : ℕ, ∀ (ι : Type) [Finite ι] (w : ι → AlgebraicPrime) (z : ι → Fin m → Qbar) (N : Subgroup GalQ), IsOpen (N : Set GalQ) →
    (Function.Injective fun i => (w i).p) → (∀ i, b ≤ (w i).p ∧ Rational I (w i) (z i)) →
    ∃ C : ℕ, ∀ (v : AlgebraicPrime) (y), C ≤ v.p → Rational I v y → ∃ (x : Fin m → Qbar) (S : Finset ℕ),
      (∀ f ∈ I, MvPolynomial.aeval x f = 0) ∧ (MulAction.stabilizer GalQ x).index ≤ C ∧
      height x ≤ C * Real.log v.p ∧ Galois.logSum S ≤ C * Real.log v.p ∧
      (∀ u : AlgebraicPrime, u.p.Prime → u.p ∉ S → ∀ k, u.abs (x k) ≤ 1) ∧ Galois.Unram S (MulAction.stabilizer GalQ x) ∧
      (∀ σ : GalQ, ∃ τ ∈ N, τ ∘ x = σ ∘ x) ∧
      (v.p ∉ S ∧ Near v.abs x y ∧ ∀ σ, v.IsFrob σ → σ ∘ x = x) ∧
      ∀ i, (w i).p ∉ S ∧ ∃ τ : GalQ, Near (w i).abs (τ ∘ x) (z i) ∧ ∀ σ, (w i).IsFrob σ → σ ∘ τ ∘ x = τ ∘ x

end ShtukaTheory.Abelian.Reference
