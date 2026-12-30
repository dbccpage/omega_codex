import Gln.GaussianModel.RankTwo.Points.Cuts.Defs
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Defs

namespace RankTwoForms.Leaf.Near
open GaussianFoundations ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

structure Probes (w : Weight P) (F : Samp K P) (μ t : ℝ) (V : Samp K P) (D ε : ℝ) : Prop where
  pos : 0 < μ
  rank (z) : F.rank z = w F.rank
  rank_pos : 0 < w F.rank
  flat : (1 - ε) * (t * μ) * w F.rank ≤ (F.map red).hull w (t * μ)
  wears : (F.map red).SampledCutSharesBounded w (V.map red) (t / D + ε) ε
  high : (F * V).hull w (2 * D * μ) ≤ (D + 1) * μ * w (F * V).rank

end RankTwoForms.Leaf.Near
