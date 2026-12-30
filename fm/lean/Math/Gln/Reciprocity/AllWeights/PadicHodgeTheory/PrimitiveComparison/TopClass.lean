import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.ComparisonMap
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveSpaceSmooth
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.TopClass
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.TopClassProjectiveSpace

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem smooth_proper_projectiveSpace (R : Type) [CommRing R] (N : ℕ) : UnitarySimilitudeShimura.SP N (ProjSpace.π R N) := LocalisationBaseTransfer.sp R N

theorem connectedSpace_projectiveSpace_baseChange (N : ℕ) : ConnectedSpace (UnitarySimilitudeShimura.bc (ProjSpace.π ℤ_[p] N) (φp p) : Scheme.{0}) :=
  LocalisationBaseTransfer.connected ℤ_[p] (Qp p) N

theorem exists_top_class (N : ℕ) : ∃ c : ℕ, ∀ n, ∃ h : PerfectRingCohomology.EtaleCohomologyModPower p (EtaleSheafToFunctor.GeometricFibre₂ (ProjSpace.π ℤ_[p] N) (φp p)) (N + N) n, ∀ k : ℕ,
    (p : ℤ_[p]) ^ k • EtaleSheafToFunctor.αf (f := ProjSpace.π ℤ_[p] N) (AlgClosureEmbCompletion p) (N + N) n h = 0 → n ≤ k + c :=
  LocalisationBaseTransfer.exists_class_proj (AlgClosureEmbCompletion p) LocalisationBaseTransfer.exists_emb.some N

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
