import Gln.GaussianModel.RankTwo.Leaf.Heights.Main
import Gln.GaussianModel.RankTwo.Leaf.Jensen.Main
import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.Main
import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.Main

namespace RankTwoForms.Leaf
open GaussianFoundations Maass Filter

theorem exists_sheets {τ : Scale} {F : Lin} [Tensor F] [Complete F] [IsRich F] {𝒜 : Line τ F} (𝓛 : Leaf 𝒜) :
    ∃ (H : Heights 𝓛.toFunctions) (l : Links 𝓛 H), ∀ {I : Type} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
      (V : ∀ i, Place 𝓛.toFunctions (K i)) (f : Filter I), Liouville V f →
        ∃ S : ∀ i, Sheets H (l.origin (V i)), ∀ η > 0, ∀ᶠ i in f, -η ≤ (S i).critical := by
  obtain ⟨H, j⟩ := HeightClaims.out 𝓛.toFunctions
  obtain ⟨l⟩ := LinkClaims.out 𝓛 H j
  exact ⟨H, l, fun V f => GreenClaims.critical l V f fun i => j (V i)⟩

end RankTwoForms.Leaf
