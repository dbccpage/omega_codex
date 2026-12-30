import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.LowerBounds
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.Rank

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Label K Hs Γ G} {w : ℝ}

theorem Label.Source.rk_canonical (T : L.Source (canonical w)) (p : 0 < w) : rk T.space = L.cellUnit * (rate * w) ^ 2 :=
  (T.rk_canonical_le p).antisymm (Lists.le_rk ⟨L, w, p, T⟩)

end SteinbergRankThree.Lam
