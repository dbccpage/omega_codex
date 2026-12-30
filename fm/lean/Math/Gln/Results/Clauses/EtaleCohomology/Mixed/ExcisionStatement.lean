import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.Mixed

def ExcisionOverField : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) (V), IsSeparatedOfFiniteType f →
  IsRelProj f π → IsIso (π ∣_ V) → ∀ i n, Function.Bijective (relPull f ℓ π rfl V (π ⁻¹ᵁ V) i n)

end MainClauses.ArithmeticGeometry.Mixed
