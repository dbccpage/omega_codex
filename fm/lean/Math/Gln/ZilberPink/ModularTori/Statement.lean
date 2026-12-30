import Mathlib
import Gln.ZilberPink.Tori.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularTori

noncomputable section

def modularCoordinates {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin a → ℂ := fun i => P (Fin.castAdd n i)

def torusCoordinates {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin n → ℂ := fun j => P (Fin.natAdd a j)

def Sub (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ j : Fin n, MvPolynomial.X (Fin.natAdd a j) ∉ q

def ModularTorusComplexPoints (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Set (Fin (a + n) → ℂ) :=
  {P | P ∈ ZilberPinkModularCurves.ComplexZeroSet q ∧ ∀ j : Fin n, torusCoordinates P j ≠ 0}

def defect (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : ℤ :=
  ((sInf {r : ℕ | ZilberPinkModular.LiesInSpecialDimLe (modularCoordinates '' ModularTorusComplexPoints a n q) r} : ℕ) : ℤ) +
    ((n : ℤ) - (ZilberPinkTori.relRank (torusCoordinates '' ModularTorusComplexPoints a n q) : ℤ)) - (ZilberPinkModular.transcendenceDimension q : ℤ)

def ZilberPinkAtypicalInModularTori : Prop :=
  ZilberPinkTori.TermsRel → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (a + n)) ℂ)),
      (∀ q ∈ Qs, Sub a n q ∧ p ≤ q ∧ defect a n q < e) ∧
        ∀ q, Sub a n q → p ≤ q → defect a n q < e → ∃ q' ∈ Qs, q' ≤ q

def FiniteOptimalInModularTori : Prop :=
  ZilberPinkTori.TermsRel → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    {q | Sub a n q ∧ p ≤ q ∧ ∀ q', Sub a n q' → p ≤ q' → q' < q → defect a n q < defect a n q'}.Finite

theorem sub_bot (a n : ℕ) : Sub a n ⊥ :=
  ⟨Ideal.isPrime_bot, fun _ h => MvPolynomial.X_ne_zero _ (Ideal.mem_bot.1 h)⟩

end

end ModularTori
