import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Statement

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry.DualFunctionalEquation

def St_geometric : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsGeometric ρ → IsGeometric (dual ρ)

end MainClauses.ArithmeticGeometry.DualFunctionalEquation
