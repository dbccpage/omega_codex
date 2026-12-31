import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Statement

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Eigen
open CharactersWithLocalConditions (Fld)

def St_casimir : Prop := ∀ (𝕜 H : Type) [RCLike 𝕜] [Group H] (n : ℕ) (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (l : Multiset ℂ), RamanujanSelberg.InfAt j φ l → Casimir j φ (casimirValue n l)
def St_local : Prop := St_centre → ∀ (k : Fld) [NumberField k] (n : ℕ), 0 < n → Local k n
def St_artin : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ), Artin k n

end MainClauses.ArithmeticGeometry.Eigen
