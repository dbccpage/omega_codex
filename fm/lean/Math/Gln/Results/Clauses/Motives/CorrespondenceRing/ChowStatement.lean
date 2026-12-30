import Gln.Results.Clauses.Motives.Correspondences.ChowStatement

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

open Projector (combination IsAutomorphicMotive Operator)

def Composition : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ c c' : Correspondence d f,
  ∃ p : Correspondence d f →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), c.act ℓ i * c'.act ℓ i = p.sum fun z q => (q : ℚ_[ℓ]) • z.act ℓ i

def Polynomials : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (E : Type) [Field E] [NumberField E]
  (p : Correspondence d f →₀ E) (i : ℕ), ∃ Q : Polynomial E, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ), ∃ _ : Module.Finite ℚ_[ℓ] (Projector.Cohomology f ℓ i),
    (combination (Correspondence.act ℓ i) p j).charpoly = Q.map j

def IsNumericallyTrivial {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (d : ℕ) {ℓ i : ℕ} [Fact ℓ.Prime] (u : Operator f ℓ i) : Prop :=
  ∀ c : Correspondence d f, LinearMap.trace (PadicAlgCl ℓ) _ (u * (c.act ℓ i).baseChange (PadicAlgCl ℓ)) = 0

def Lifting : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (E : Type) [Field E] [NumberField E]
  (p : Correspondence d f →₀ E) (i : ℕ) (ℓ₀ : ℕ) [Fact ℓ₀.Prime] (j₀ : E →+* PadicAlgCl ℓ₀),
    let u (q : Correspondence d f →₀ E) (ℓ : ℕ) [Fact ℓ.Prime] := combination (Correspondence.act ℓ i) q
    (IsNumericallyTrivial d (u p ℓ₀ j₀) → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsNumericallyTrivial d (u p ℓ j) ∧ IsNilpotent (u p ℓ j)) ∧
    (IsNumericallyTrivial d (u p ℓ₀ j₀ ^ 2 - u p ℓ₀ j₀) → ∃ p' : Correspondence d f →₀ E,
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (u p' ℓ j) ∧ IsNumericallyTrivial d (u p' ℓ j - u p ℓ j) ∧ (IsIdempotentElem (u p ℓ j) → u p' ℓ j = u p ℓ j)) ∧
      ∀ m : ℤ, ∃ n P, IsAutomorphicMotive (fun ℓ _ => u p' ℓ) m n P)

def RingResult : Prop := Result ∧ Examples ∧ Composition ∧ Polynomials ∧ Lifting

end MainClauses.ArithmeticGeometry.Chow
