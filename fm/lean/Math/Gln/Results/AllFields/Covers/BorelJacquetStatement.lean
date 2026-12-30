import Gln.Results.Clauses.GaloisRepresentations.Covers.EveryPlaceStatement
import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.Statement
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers

set_option autoImplicit false

open NumberField Filter

def MainClauses.ArithmeticGeometry.AllSums.BorelJacquetCompatibility : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ n ≥ 1, (∀ φ : FormsOfAllRanks.Statement.Eigenform n F, ∃! π : AutomorphicRepresentation.Rep F n, π.IsUnitaryCuspidalWithSatake (FormsAsCovers.Statement.params φ)) ∧
    ∀ π : AutomorphicRepresentation.Rep F n, π.Cuspidal → π.Unitary → ∃ φ : FormsOfAllRanks.Statement.Eigenform n F, π.HasSatakeFamily (FormsAsCovers.Statement.params φ)) ∧
  ∀ α : GeneralLinearForms.SatakeSystemBackground.Sys F, GeneralLinearForms.LanglandsGroupStatements.IsWeaklyAutomorphic α ↔
    ∃ (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, AutomorphicRepresentation.Rep F (m i)) (a : Fin r → GeneralLinearForms.SatakeSystemBackground.Sys F), (∀ i, (π i).IsUnitaryCuspidalWithSatake (a i)) ∧ ∀ᶠ v in cofinite, α v = ∑ i, a i v
