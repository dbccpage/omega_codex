import Gln.Reciprocity.LocalLanglands.GodementJacquet.Measure
import Gln.Reciprocity.LocalLanglands.GodementJacquet.TorusIntegral
import Gln.Reciprocity.LocalLanglands.GodementJacquet.IntegralComparison
import Gln.Reciprocity.LocalLanglands.GodementJacquet.WhittakerFunctionals
import Gln.Reciprocity.LocalLanglands.GodementJacquet.HigherRank
import Gln.Reciprocity.LocalLanglands.GodementJacquet.RankOne
import Gln.Reciprocity.LocalLanglands.GodementJacquet.Tensor
import Gln.Reciprocity.LocalLanglands.GodementJacquet.RankinSelbergProduct
import Gln.Reciprocity.LocalLanglands.GodementJacquet.ParameterFactors

namespace LocalLanglandsTheory

theorem godementJacquetIntegrals_holds : GodementJacquetIntegrals := godementJacquetIntegrals_of j_measure j_torus

theorem godementJacquetAndParameter_of (given : J_given) : GodementJacquetAndParameter :=
  have h := godementJacquet_of (j_high given godementJacquetIntegrals_holds j_model) (j_one given j_measure godementJacquetIntegrals_holds j_model)
  ⟨h, rec_of j_model h⟩

theorem godementJacquetPairFactors_of (given : J_given) : GodementJacquetPairFactors := fun h D hD =>
  pairs_of h.1 ((godementJacquetAndParameter_of given).2 h.1) (j_product j_tensor h D hD)

end LocalLanglandsTheory
