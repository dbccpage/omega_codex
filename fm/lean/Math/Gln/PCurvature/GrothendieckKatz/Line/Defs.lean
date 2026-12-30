import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

open Polynomial
open scoped PowerSeries
open scoped Matrix

namespace GrothendieckKatz

variable {k R ι : Type} [Field k] [CommRing R] [Fintype ι] [DecidableEq ι]

def IsRationalSeries (f : R⟦X⟧) : Prop :=
  ∃ q P : R[X], IsUnit (q.coeff 0) ∧ (q : R⟦X⟧) * f = P

structure IsZeroCurvatureSystem (a : Matrix ι ι R⟦X⟧) : Prop where
  rational : ∀ i j, IsRationalSeries (a i j)
  zero : ∃ (B : Subalgebra ℤ R) (p₀ : ℕ), B.FG ∧ ∀ p ≥ p₀, p.Prime → ∀ i j m, ∃ b ∈ B,
    PowerSeries.coeff m (iterMatrix (PowerSeries.derivative (R := R)) a p i j) = p * b

def component [Module k R] (ℓ : R →ₗ[k] k) (f : R⟦X⟧) : k⟦X⟧ :=
  PowerSeries.mk fun m => ℓ (PowerSeries.coeff m f)

variable (k) in
def SeriesForm : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : Matrix ι ι k⟦X⟧), IsZeroCurvatureSystem a →
    ∀ z : ι → k⟦X⟧, PowerSeries.derivative (R := k) ∘ z = z ᵥ* a → ∀ i, IsAlgebraic k[X] (z i)

def companion {ν : ℕ} (c : Fin (ν + 1) → R) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) R :=
  Matrix.of fun i j => if j = Fin.last ν then c i else if (i : ℕ) = j + 1 then 1 else 0

structure IsFuchsianEquation {ν : ℕ} (Q : R[X]) (b : Fin (ν + 1) → R[X]) (y : R⟦X⟧) : Prop where
  monic : Q.Monic
  separable : Q.Separable
  pos : 0 < Q.natDegree
  degree : ∀ j, (b j).natDegree ≤ (ν + 1 - j) * (Q.natDegree - 1)
  eq : (Q : R⟦X⟧) ^ (ν + 1) * (PowerSeries.derivative (R := R))^[ν + 1] y =
    ∑ j, (b j : R⟦X⟧) * ((Q : R⟦X⟧) ^ (j : ℕ) * (PowerSeries.derivative (R := R))^[j] y)

def IsFuchsianAtInfinity (Q : R[X]) (B : Matrix ι ι R[X]) (w : ι → ℕ) : Prop :=
  ∀ i j m, (B i j).coeff m ≠ 0 → m + w j + 1 ≤ Q.natDegree + w i

def IsRationalSolution (Q : R[X]) (B : Matrix ι ι R[X]) (h : R[X]) (u : ι → R[X]) : Prop :=
  ∀ i, Q * (h * derivative (u i) - derivative h * u i) = h * (B *ᵥ u) i

end GrothendieckKatz
