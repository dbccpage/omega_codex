import Gln.Results.Clauses.GaloisRepresentations.LGroup.DescentStatement

set_option autoImplicit false

open NumberField

noncomputable section
namespace MainClauses.ArithmeticGeometry.Twist
open AutomorphicRepresentationsGL Transfer
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF twI)

def Tate : Prop := ∀ (k : Fld) [NumberField k] (c : Gal k → Gal k → Circle), Continuous (Function.uncurry c) → (∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) →
  ∃ b : Gal k → Circle, Continuous b ∧ ∀ x y, c x y * b (x * y) = b x * b y

def Descent : Prop := ForAll fun k K _ _ h => GalOver k K → ∀ π : CF K, (∀ σ ∈ aut h, π.f.cj σ.toRingEquiv = π.f) →
  ∃ (χ : Hecke K) (τ : CF k), IsOfFinOrder χ.χ ∧ (∀ σ ∈ aut h, χ.cusp.cj σ.toRingEquiv = χ.cusp) ∧ τ.rk = π.rk ∧ (π.f.Unitary → τ.f.Unitary) ∧ IsBaseChange h {τ} (twI χ {π})

end MainClauses.ArithmeticGeometry.Twist
