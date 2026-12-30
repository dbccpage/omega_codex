import Gln.Results.Clauses.Schemes.Modifications.ResolutionStatement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Resolution

namespace MainClauses.ArithmeticGeometry.SchemeModifications

def St_cover : Prop := ∀ (κ : Type) [Field κ] [CharZero κ] (X : Scheme.{0}) (f : X ⟶ Spec (.of κ)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIntegral X],
  ∃ (d : ℕ) (Y O : Scheme.{0}) (g : Y ⟶ Spec (.of κ)) (j : O ⟶ Y) (π : O ⟶ X) (W : X.Opens), IsVariety d g ∧ IsIntegral Y ∧ IsIntegral O ∧ IsOpenImmersion j ∧
    j ≫ g = π ≫ f ∧ (W : Set X).Nonempty ∧ IsProper π ∧ Surjective π ∧ IsIso (π ∣_ W) ∧ (IsProper f → IsIso j)

end MainClauses.ArithmeticGeometry.SchemeModifications
