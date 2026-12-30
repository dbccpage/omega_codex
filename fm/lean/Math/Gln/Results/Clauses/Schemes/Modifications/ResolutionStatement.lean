import Gln.Reciprocity.AllWeights.Schemes.Bertini.HomogeneousCoordinates

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Resolution

def IsProjective {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) : Prop :=
  ∃ (n : ℕ) (e : X ⟶ Space R n), IsClosedImmersion e ∧ e ≫ Space.π R n = f

def St_Resolution : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)), IsIntegral X → IsProjective f →
    ∃ (d : ℕ) (Y : Scheme.{0}) (π : Y ⟶ X) (U : X.Opens), IsIntegral Y ∧ IsVariety d (π ≫ f) ∧ (U : Set X).Nonempty ∧ IsIso (π ∣_ U)

end MainClauses.ArithmeticGeometry.Resolution
