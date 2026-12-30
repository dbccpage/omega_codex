import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.Rate
import Gln.GaussianModel.SteinbergForms.Model.Reduction.GroundFieldPoints

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology

theorem eventually_swift [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} (S : O.Stretch) (𝒱) : ∀ᶠ 𝔊 in generalGround S 𝒱, 𝔊.HasProportionalRate :=
  let ⟨s, c, h⟩ := Sheets.HasProportionalRate.keeping_swift S; eventually_generalGround.2 ⟨s, c, fun 𝔊 => h ⟨_, 𝔊⟩⟩

end SteinbergForms
