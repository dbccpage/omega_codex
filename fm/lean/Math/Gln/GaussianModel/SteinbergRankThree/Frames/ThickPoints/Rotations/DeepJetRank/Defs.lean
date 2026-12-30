import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

def Shows (F : Framing K) (g : G) (V : Set Gt) : Prop := V ⊆ onLeaf (G.toGt g) '' F.label.window

end SteinbergRankThree.Rotations
