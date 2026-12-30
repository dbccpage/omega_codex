import Mathlib
import Gln.AbelianVarieties.IsogenyEstimate.Statement
import Gln.ZilberPink.ModularCurves.Statement
import Gln.ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular

noncomputable section

open MvPolynomial

abbrev ModularTorusPolynomialRing (n k : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin k) ZilberPinkModularCurves.Qb

def ModularTorusZeroSet {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∀ F ∈ p, MvPolynomial.aeval P F = 0}

def OpenComplexPoints {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ ModularTorusZeroSet p ∧ ∀ j : Fin k, P (Sum.inr j) ≠ 0}

def OpenAlgebraicPoints {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∃ Q : Fin n ⊕ Fin k → ZilberPinkModularCurves.Qb, (∀ F ∈ p, MvPolynomial.eval Q F = 0) ∧
    (∀ j : Fin k, Q (Sum.inr j) ≠ 0) ∧ P = fun v => algebraMap ZilberPinkModularCurves.Qb ℂ (Q v)}

def modularCoordinates₂ {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) : Fin n → ℂ := fun i => P (Sum.inl i)

def torusLaurentMonomial {n k : ℕ} (a : Fin k → ℤ) (P : Fin n ⊕ Fin k → ℂ) : ℂ :=
  ∏ j : Fin k, P (Sum.inr j) ^ (a j)

def IsModularTorusCurve {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Prop :=
  p.IsPrime ∧ ringKrullDim (ModularTorusPolynomialRing n k ⧸ p) = 1 ∧ ∀ j : Fin k, MvPolynomial.X (Sum.inr j) ∉ p

def NotInProperSpecial {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Prop :=
  (∀ (i : Fin n) (c : ℂ), ZilberPinkModularCurves.IsCMValue c → ∃ P ∈ OpenAlgebraicPoints p, P (Sum.inl i) ≠ c) ∧
  (∀ (i i' : Fin n) (N : ℕ), i ≠ i' → ∃ P ∈ OpenAlgebraicPoints p, ¬ ZilberPinkModularCurves.ModRel N (P (Sum.inl i)) (P (Sum.inl i'))) ∧
  ∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ OpenAlgebraicPoints p, torusLaurentMonomial a P ≠ 1

def IsMonomialConstant {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (a : Fin k → ℤ) : Prop :=
  ∃ c : ℂ, ∀ P ∈ OpenAlgebraicPoints p, torusLaurentMonomial a P = c

def ModularModularPoints {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ ModularTorusZeroSet p ∧ ∃ i i' i₂ i₂' : Fin n, s(i, i') ≠ s(i₂, i₂') ∧
    ZilberPinkModularCurves.IsSpecialPair (modularCoordinates₂ P) i i' ∧ ZilberPinkModularCurves.IsSpecialPair (modularCoordinates₂ P) i₂ i₂'}

def ModularMultiplicativePoints {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ OpenComplexPoints p ∧ (∃ i i' : Fin n, ZilberPinkModularCurves.IsSpecialPair (modularCoordinates₂ P) i i') ∧
    ∃ a : Fin k → ℤ, a ≠ 0 ∧ torusLaurentMonomial a P = 1}

def DoublyMultiplicativePoints {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ OpenComplexPoints p ∧ ∃ a a' : Fin k → ℤ, LinearIndependent ℤ ![a, a'] ∧
    torusLaurentMonomial a P = 1 ∧ torusLaurentMonomial a' P = 1}

def MM : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p → NotInProperSpecial p → (ModularModularPoints p).Finite

def ModularMultiplicativeFinitenessOfAbcPoly : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p → NotInProperSpecial p → (ModularMultiplicativePoints p).Finite

def GG : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ OpenAlgebraicPoints p, torusLaurentMonomial a P ≠ 1) →
    (∃ j₀ : Fin k, ∀ a : Fin k → ℤ, a ≠ 0 → a j₀ = 0 → ¬ IsMonomialConstant p a) → (DoublyMultiplicativePoints p).Finite

def MaurinTheorem : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ OpenAlgebraicPoints p, torusLaurentMonomial a P ≠ 1) → (DoublyMultiplicativePoints p).Finite

def ConditionalZilberPinkModularTorusCurves : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p → NotInProperSpecial p → (DoublyMultiplicativePoints p).Finite →
      (ModularModularPoints p ∪ ModularMultiplicativePoints p ∪ DoublyMultiplicativePoints p).Finite

end

end ZilberPinkModular
