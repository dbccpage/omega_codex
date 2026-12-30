import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.IntegralFunctions
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.Scalar
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.LinearGrowth

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Absolute Absolute.Flat

variable {k K : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] {j : SitedFieldEmbedding k K} (h : IsTrivialValuationOn j)
include h

theorem IsTrivialValuationOn.slowField_scalar {s : K.Map Unit Unit} (o : On ∅ s.graph) : slowField j.range s.graph :=
  (nonempty_halves h.isConst.rich).some.mem_slowField o

theorem IsTrivialValuationOn.imitable : Imitable j (slowField j.range) := by
  have := h.isConst
  obtain ⟨a⟩ := nonempty_halves j.rich_range
  exact imitable_of_shifts (by simpa using a.slow (s := scalarMap 1) (by simp)) a.shifts fun t => by simpa using h.slowField_scalar (s := scalarMap t) (by simp)

theorem IsTrivialValuationOn.flat : ValuedFlat j (slowField j.range) := h.imitable.flat

end SteinbergForms
