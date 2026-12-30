import Gln.Results.Clauses.AutomorphicForms.Eigenforms.ComparisonStatement

set_option autoImplicit false

namespace SectionsAndComplements.Close.Two
open MainClauses.ArithmeticGeometry.Eigen (IsVector HasPolynomials)
open GeneralLinearForms.MainStatements₂ (GaloisRep)
open RankTwoForms.Statement (Eigenform)
open FiniteCoverTheory.Statement (IsAlgebraic IsIrreducible)

variable (k : CharactersWithLocalConditions.Fld) [NumberField k]

structure Converse : Prop where
  unique (f : Eigenform k) (r r' : GaloisRep k ℂ 2) : HasPolynomials f r → HasPolynomials f r' → ∃ a, ∀ s, r' s = a * r s * a⁻¹
  fibre (f f' : Eigenform k) (σ) (r : GaloisRep k ℂ 2) : IsVector f.φ σ → HasPolynomials f r → (HasPolynomials f' r ↔ IsVector f'.φ σ)
  converse (r : GaloisRep k ℂ 2) : IsIrreducible r → ∃ (f : Eigenform k) (σ : AutomorphicRepresentationsGL.Cusp k (Fin 2)), IsAlgebraic f 0 ∧ HasPolynomials f r ∧ IsVector f.φ σ ∧
    ∀ v : RamanujanSelberg.Pl k, ¬v.asIdeal ∣ f.level ↔ (σ.loc v).Sph

def RankTwoAndConverse : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], MainClauses.ArithmeticGeometry.Eigen.RankTwo k ∧ Converse k

def Existence : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], ∃ f : Eigenform k, IsAlgebraic f 0

end SectionsAndComplements.Close.Two
