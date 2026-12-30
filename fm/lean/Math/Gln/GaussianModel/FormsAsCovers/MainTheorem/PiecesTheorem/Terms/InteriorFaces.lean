import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.GenericHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.MapsOntoFaces

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior.View
open Model Model.Over

variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F} {S : Products.Generic.Site W} {n : ι}
  (V : View S n)

structure IsTrue : Prop where
  pencils : V.T.HasPencils
  taut : IsTaut V.M
  liftingCondition : Yoneda.IsFed V.M
  high : Grand.Limit.IsConvex (V.o - V.T.deg 1).1

variable {V} (h : V.IsTrue) (ρ σ : Sect (W.Y n) H)

def IsTrue.interior : Face V.o (V.odd.ker ρ) V.Z := have := h.taut.space; (V.V.nonempty h.pencils h.taut h.liftingCondition h.high (V.odd.isUniformUpTo_ker_and_rest h.taut ρ 1).1 (V.odd.fg_ker ρ)).some
def IsTrue.rest : Face V.o (V.odd.rest ρ σ) V.Z := have := h.taut.space; (V.V.nonempty h.pencils h.taut h.liftingCondition h.high (V.odd.isUniformUpTo_ker_and_rest h.taut ρ σ).2 (V.odd.fg_rest ρ σ)).some

end FormsAsCovers.Summit.Prime.Interior.View
