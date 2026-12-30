import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.FreeJets
import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.Units
import Gln.GaussianModel.RankTwo.Leaf.Heights.NormalBasisApproximation

namespace RankTwoForms.Leaf

instance : LinkClaims := ⟨fun _ H j => have ⟨O, h⟩ := JetValueComparison.exists_aligned H j; ⟨O, fun V => h.linked V (j V), fun ψ => h.units j ψ⟩⟩

end RankTwoForms.Leaf
