import Gln.Results.AllFields.LawsOfLifts.Statement

set_option autoImplicit false

open NumberField Matrix
open scoped Classical

namespace SectionsAndComplements.Close.LawsOfLifts
open LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)

def St_class : Prop := ForFamilies fun k _ _ E _ _ => ∀ n (γ : Gal k) (φ : ComplexLGroup k E n → ℂ), (Continuous fun a : ComplexDualGroup k E n => φ ⟨a, γ⟩) →
  (∀ a b : ComplexLGroup k E n, a.right = γ → b.right = 1 → φ (b * a * b⁻¹) = φ a) → ∀ a a' : ComplexLGroup k E n, a.right = γ → a'.right = γ →
    (∀ i t (j : ℕ), γ ^ j • t = t → ((a ^ j).left i t).val.trace = ((a' ^ j).left i t).val.trace) → φ a = φ a'

def St_degrees : Prop := (∀ (n m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ), FunctorialOperations.IsAlgebraic r →
    ∃ (c : ℕ) (p : Fin c → ℕ) (a : _) (d : Fin c → ℤ), IsSumOf r (p := p) a ∧ ∀ j, FunctorialOperations.IsAlgebraic (a j) ∧ HasDegree (a j) (d j)) ∧
  ForFamilies fun k _ s E _ _ => ∀ n m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r →
    ∃ (c : ℕ) (p : Fin c → ℕ) (a : _) (d : Fin c → Fin s → ℤ), IsSumOf r (p := p) a ∧ ∀ j, IsAlgebraicLGroupRep (a j) ∧ HasDegrees (a j) (d j)

end SectionsAndComplements.Close.LawsOfLifts
