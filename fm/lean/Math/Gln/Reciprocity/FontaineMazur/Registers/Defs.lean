import Gln.Reciprocity.FontaineMazur.Ground.Defs
import Gln.Reciprocity.FontaineMazur.Registers.Pushforward
import Gln.ForMathlib.ValuedLattice.RealFiltration.Action
import Gln.ForMathlib.ValuedLattice.RealFiltration.Sum

noncomputable section

open Discrete CatZeroCone
open scoped NNReal

namespace FontaineMazurTheory

variable {Λ : DepthSpace}

class Ground.Perms (G : Ground Λ) where
  perm : LocalPerm → Embedding G.toBundle G.toBundle
  perm_one : perm 1 = .refl _
  perm_mul : ∀ g k, perm (g * k) = (perm k).trans (perm g)
  perm_trans_rename : ∀ f g, (perm g).trans (G.rename f) = (G.rename f).trans (perm (pushPerm f g))
  perm_right : ∀ g S, (perm (pushPerm IndexRelabelling.even g)).sub (G.tensor.right S) = G.tensor.right S
  perm_lat : ∀ g Y Z,
    (perm (pushPerm IndexRelabelling.even g)).lat (G.tensor.lat Y Z) = G.tensor.lat ((perm g).lat Y) Z

class Registers (G : Ground Λ) extends G.Perms where
  point : PartitionProfile → RealFiltration G.Sub
  degGE_step : ∀ x a, ((point x).step a).DegGE 0
  perm_step : ∀ g x a, (perm g).sub ((point x).step a) = (point (g • x)).step a
  rename_step : ∀ f (ξ : Site →₀ ℝ) a, (G.rename f).sub ((point (.ofCoeffs ξ)).step a) =
    (point (.ofCoeffs (ξ.embDomain (relabelSite f)))).step a
  point_smul : ∀ (c : ℝ≥0) x, point (c • x) = c • point x
  point_add : ∀ ξ η, point (.ofCoeffs (ξ + η)) = point (.ofCoeffs ξ) ∔ point (.ofCoeffs η)
  mean_point : ∀ x, (point x).mean = 0
  norm_point_sq : ‖point (.block 1 {(2, 0)})‖ ^ 2 = Real.log 2
  tail_le : ∀ x r, |MetricLattice.layerCakeIntegrand val (point x).step r| ≤
    Real.exp (2 ^ 17 * ‖point x‖ ^ 2 + 2 - |r|)

end FontaineMazurTheory
