import Gln.Results.Clauses.LFunctions.Poles.Statement

set_option autoImplicit false

open NumberField Matrix
open scoped Classical

namespace MainClauses.ArithmeticGeometry.LFunctionPoles
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

def St_count : Prop := ∀ (G E : Type) [Group G] [Field E] [IsAlgClosed E] [CharZero E] (r : ℕ) (ρ : G →* GL (Fin r) E) (ι : Type) (M : Multiset ι) (d : ι → ℕ)
  (τ : ∀ i, G →* GL (Fin (d i)) E) (χ : G →* E), (∀ i ∈ M, IsIrreducible (τ i)) → (∀ g, (ρ g).val.trace = (M.map fun i => (τ i g).val.trace).sum) →
  Occurs ρ χ (M.filter fun i => ∀ g, (τ i g).val = χ g • (1 : Matrix (Fin (d i)) (Fin (d i)) E)).card

def St_tate : Prop := St_count → LocalLanglandsTheory.CompatibilityPrerequisites → ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity → ∀ (F : Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (A : Isob F), Continuous ρ → IsLAlgebraic A → Matches σ ρ A →
  ∀ j : ℤ, Occurs ρ (tateCharacter F ℓ j) (A.count (normPower F (-j)))

end MainClauses.ArithmeticGeometry.LFunctionPoles
