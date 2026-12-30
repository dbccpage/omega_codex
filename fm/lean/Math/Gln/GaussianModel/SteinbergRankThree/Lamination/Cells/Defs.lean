import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Points
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

def Cuts.jetsOn (L : Cuts K Hs G) (Z : Set G) (z : Hs) (t : ℝ) : L.End := L.only Z * L.app fun i => taylorPoly (expo t i) z

def Cuts.cellKer (L : Cuts K Hs G) (x : Point) (ψ : Gt → ℝ) : L.Sub :=
  ⨅ (u : Gt) (z) (_ : u • x = point z) (t) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, t ≤ ψ (onLeaf u g)), LinearMap.ker (L.jetsOn Z z t)

def Cuts.cellUnit (L : Cuts K Hs G) : ℝ := L.unit * haarRatio / 2

theorem Cuts.cellUnit_pos (L : Cuts K Hs G) : 0 < L.cellUnit := half_pos (mul_pos L.unit_pos haarRatio_pos)

variable (K) in
structure Framing where
  label : Label K Hs Γ G
  w : ℝ
  pos : 0 < w
  source : label.Source (canonical w)

end SteinbergRankThree.Lam
