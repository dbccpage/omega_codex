import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

namespace Multi


variable {W X X' Y Z P P' : Scheme.{0}}

def Generic (φ : X ⟶ P) : Prop := ∃ V : P.Opens, Nonempty V ∧ Etale (φ ∣_ V) ∧ Dense ((φ ⁻¹ᵁ V : X.Opens) : Set X)

end Multi

end MainClauses.ArithmeticGeometry.ProperChow
