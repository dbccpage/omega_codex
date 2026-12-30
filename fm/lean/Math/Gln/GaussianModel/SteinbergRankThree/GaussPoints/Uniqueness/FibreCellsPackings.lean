import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.LocalCells
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

namespace Setting
variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} (𝓢 : Setting 𝓜 x)

theorem hasCells (M : Multiplicity 𝓢.V) : M.HasCells := M.hasCells 𝓢.field_eq

theorem hasPackings : 𝓢.B.HasPackings := 𝓢.B.packings.out

end Setting
end SteinbergRankThree.Gauss
