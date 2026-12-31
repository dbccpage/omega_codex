import Gln.GaussianModel.RankTwo.Automorphic.Covers.Traces
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.SymmetricPowers

namespace Automorphic

instance hasTempered : HasTempered where
  out V f h := by
    choose α β a b roots using fun v => h.exists_roots (V.Fr v)
    obtain ⟨c, one, le, large, k⟩ := Weil.HasLocal.coefficients h roots
    have unit (v) := And.intro (a v) (b v)
    exact ⟨⟨c, one, le, α, β, unit, large, Weil.HasConductors.out h one le k, V.powers h unit roots⟩, roots⟩

end Automorphic
