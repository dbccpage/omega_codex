import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.RankTwo.GenericSurface.CoordinateHypotheses
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.FixedPointSize

noncomputable section
namespace RankTwoForms
open GaussianFoundations Maass Lattices Planes Filter Topology Real
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

namespace Planes.Rules
variable (Y : Rules W) (g : Anchor) (m : Member)

def fn (t : Posn) : L.Sub Unit := Y.member (.ofPoint g.g 1 (.exp t.lift) g.sheet) m

def count (t : Posn) : ℝ := Y.ex (m.problem (.ofPoint g.g 1 (.exp t.lift) g.sheet)) - Y.least (some g, m)

def cost (i : Fin 2) : ℝ := 2 * Y.C * m.scale i * log (size (m.point g))

end Planes.Rules

class Square.HasMembers [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] (Y : Coordinate W) : Prop where
  mem {P : Problem} : P.α = 0 → Θ.field (Y.val P)
  tr_val {P : Problem} (t : Leg) : P.α = 0 → Θ.tr (posn t.log) (Y.val P) = Y.val (P.scale t t)
  isFn (g m) : Q.IsFn₂ (Y.fn g m)
  memberBoundedAtBothEndsCost (g m) : BoundedAtBothEndsCost Θ.field (Y.cost g m 0) (Y.cost g m 1) (Y.fn g m)
  uniformContinuous (g m) : UniformContinuous (Y.fn g m) ∧ UniformContinuous (Y.count g m)
  drift_le : ∃ C > 0, ∀ g m h t, 0 < h → Q.drift h (Y.fn g m) t ≤ C * √(h / m.scale 1 + Y.count g m t)
  tendsto_count (g m) : Tendsto (Y.count g m) (cocompact Posn) (𝓝 0)
  integral_count : ∃ C > 0, ∀ g m (t : Posn), ∫ σ in boxAt t 1, Y.count g m σ ≤ C * √(log (size (m.point g)) * exp (m.skew - |t.1|))

end RankTwoForms
