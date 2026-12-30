import Gln.GaussianModel.SteinbergRankThree.Shimura.Points
import Gln.GaussianModel.SteinbergRankThree.Separation.WeilNumbers.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.HaarMeasure
import Gln.GaussianModel.SteinbergRankThree.Surface.Defs

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations.Motives
variable [Datum] {p : ℕ} [Fact p.Prime]

structure Periodic (ι : Qbar →+* PadicAlgCl p) (s : Split ℚ_[p]) (n : ℕ) (γ : G) (y : CMPoint) : Prop where
  ordinary : y.Ordinary ι s
  levi : Commute (s.mat γ.1.1) (Matrix.single 0 0 1)
  fixed : G.toGt (s.sl (Separation.slope p ^ n) * γ) • y = y

def Sparse (V : Set Gt) (t : Finset CMPoint) : Prop := ∀ y ∈ t, ∀ g ∈ V, g • y ∈ t → g • y = y

end SteinbergRankThree.Gauss.Count
