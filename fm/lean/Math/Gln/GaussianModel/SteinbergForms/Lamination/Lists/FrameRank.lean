import Gln.GaussianModel.SteinbergForms.Lamination.Lists.LowerBounds
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.RankBounds

namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem Framing.rk_space (T : Framing K) : rk T.source.space = cellUnit T.label.toCuts * 𝔾.vol (rate • T.w) := (Lists.rk_le T).antisymm (Lists.le_rk T)

end SteinbergForms.Lam
