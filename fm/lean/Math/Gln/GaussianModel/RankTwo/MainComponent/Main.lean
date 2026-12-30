import Gln.GaussianModel.RankTwo.MainComponent.Local.Main
import Gln.GaussianModel.RankTwo.MainComponent.RaisingExponents.Main
import Gln.GaussianModel.RankTwo.MainComponent.Curve.Main
import Gln.GaussianModel.RankTwo.MainComponent.Pencil.Main
import Gln.GaussianModel.RankTwo.MainComponent.Diagonal.Main
import Gln.GaussianModel.RankTwo.MainComponent.Lines.Main

namespace RankTwoForms.Component
open GaussianFoundations Maass

theorem claims {K : Lin} [Tensor K] [ValuedField K] {P I : Type} (𝓢 : Surface K P) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] :
    Rows 𝓢 𝒰 ∧ OppositeSectionBounds 𝓢 𝒰 ∧ Maximum 𝓢 𝒰 ∧ Curve 𝓢 𝒰 ∧ Lines 𝓢 𝒰 ∧ Exact 𝓢 𝒰 := by and_intros <;> infer_instance

end RankTwoForms.Component
