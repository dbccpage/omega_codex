import Gln.Results.AllFields.OpenVarieties.Statement

set_option autoImplicit false

open NumberField AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (IsSeparatedOfFiniteType)

variable (F : Type) [Field F]

def Geometric : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens), IsSeparatedOfFiniteType f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (cohomology f U ℓ i).HasMatrix ρ → Model.Geometric ρ

def Compactifications : Prop :=
  ∀ (U : Scheme.{0}) (u : U ⟶ Spec (.of F)), IsSeparatedOfFiniteType u → ∃ (X : Scheme.{0}) (j : U ⟶ X) (f : X ⟶ Spec (.of F)), IsOpenImmersion j ∧ IsProper f ∧ j ≫ f = u

end MainClauses.ArithmeticGeometry.FiniteType
