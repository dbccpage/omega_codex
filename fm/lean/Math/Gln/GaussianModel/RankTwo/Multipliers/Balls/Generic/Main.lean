import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.Curves

namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

theorem eventually_small {K : Ground} (O : Origin K) : ∀ᶠ B in atTop, O.Small B := by
  filter_upwards [O.eventually_proper, eventually_forall_ge_atTop.2 (Balls.eventually_separated O)] with B p h
  exact ⟨p, fun f z l => ((h _ l).map f).isGeneric ((proper_map f).2 (p.mono l)) z⟩

end RankTwoForms.Origin
