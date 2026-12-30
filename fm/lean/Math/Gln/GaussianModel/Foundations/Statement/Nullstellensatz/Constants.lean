import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Types

namespace GaussianFoundations.Nullstellensatz
open Galois
variable {K Ω : Lin} [Sited K] [Complete K] [Sited Ω]

def HasNoNewConstants (j : SitedFieldEmbedding K Ω) : Prop := j.range.Swaps ⊤

structure Extension.IsFlat (E : Extension K) : Prop where
  flat : FlatExt E.j
  same : HasNoNewConstants E.j

end GaussianFoundations.Nullstellensatz
