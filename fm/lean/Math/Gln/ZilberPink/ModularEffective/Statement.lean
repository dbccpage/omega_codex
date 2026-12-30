import Mathlib
import Gln.ZilberPink.Modular.Statement
import Gln.ZilberPink.ModularCurvesEffective.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

open ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective MvPolynomial

noncomputable section

variable {n : ℕ}

def CutBy (K : Set ℂ) (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K}).radical

def DegSt (K : Set ℂ) (e : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ S : Finset (Fin n), S.card = transcendenceDimension q + 1 →
    ∃ G ∈ q, G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def InWeaklySpecialOfDimLe (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, ModRel N (x a) (x i)

def geodesicDefect (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | InWeaklySpecialOfDimLe (ComplexZeroSet q) r} : ℕ) : ℤ) - (transcendenceDimension q : ℤ)

def IsOptimalSubvariety (df : Ideal (MvPolynomial (Fin n) ℂ) → ℤ) (p q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ p ≤ q ∧ ∀ q', q'.IsPrime → p ≤ q' → q' < q → df q < df q'

def ex (n : ℕ) : ℕ := exponentialTower 3 (n + 8)

def WeaklyOptimalDegreeBound : Prop :=
  ∀ (n δ : ℕ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), 2 ≤ δ → CutBy Set.univ δ p → IsOptimalSubvariety geodesicDefect p q →
    DegSt Set.univ (δ ^ ex n) q ∧ ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ ComplexZeroSet q, ∃ y ∈ ComplexZeroSet q, x i ≠ y i) →
      (∀ x ∈ ComplexZeroSet q, ModRel N (x i) (x k)) → N ≤ δ ^ ex n

def ExponentialTowerBound (n δ A B D : ℕ) : ℕ := exponentialTower ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 2 ^ 16)

def OptimalModularSubvarietiesBounded (K : Set ℂ) (ω : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  {q | IsOptimalSubvariety defect p q}.Finite ∧ {q | IsOptimalSubvariety defect p q}.ncard ≤ ω ∧ ∀ q, IsOptimalSubvariety defect p q → DegSt K ω q ∧
    (∀ i c, IsCMValue c → (∀ x ∈ ComplexZeroSet q, x i = c) → IsCMValueDiscriminantLe ω c) ∧
    ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ ComplexZeroSet q, ¬ IsCMValue (x i)) → (∀ x ∈ ComplexZeroSet q, ModRel N (x i) (x k)) → N ≤ ω

def OptimalSubvarietyBoundOfAbc : Prop :=
  ∀ A B : ℕ, 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (n δ D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (ZilberPinkModularCurves.C.RationalAdjoinTuple t) ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)),
      AlgebraicIndependent ℚ t → FiniteDimensional (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K₀ → Module.finrank (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K₀ ≤ D →
      CutBy K₀ δ p → OptimalModularSubvarietiesBounded K₀ (ExponentialTowerBound n δ A B D) p

end

end ModularEffective
