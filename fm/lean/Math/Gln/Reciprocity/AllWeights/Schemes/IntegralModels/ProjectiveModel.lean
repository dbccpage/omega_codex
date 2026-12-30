import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology

open CategoryTheory AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

attribute [local instance] MvPolynomial.gradedAlgebra in
structure IsModel {p : ℕ} [Fact p.Prime] (d N : ℕ) {X : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) : Prop where
  closed : ∃ e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ_[p]), IsClosedImmersion e ∧ e ≫ ProjSpace.π ℤ_[p] N = f
  smooth : SmoothOfRelativeDimension d (Limits.pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap ℤ_[p] ℚ_[p])))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
