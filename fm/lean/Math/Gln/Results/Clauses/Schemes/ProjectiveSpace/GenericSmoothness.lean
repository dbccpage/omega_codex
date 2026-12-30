import Gln.Results.Clauses.Motives.Chow.Defs
import Gln.Results.Clauses.Motives.ChowGeometry.SchemeDimension
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

theorem isPure_of_dimension (K : Type) [Field K] [PerfectField K] (d : ℕ) (Z : Scheme.{0}) (z : Z ⟶ Spec (.of K)) [IsIntegral Z] :
    IsProjective z → topologicalKrullDim Z = d → IsPure d z := by
  rintro ⟨n, e, he, rfl⟩ h
  have := Space.isProper K n
  exact ⟨⟨n, e, he, rfl⟩, Dimension.exists_dense_smooth _ d h⟩

end MainClauses.ArithmeticGeometry.Chow
