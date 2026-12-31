import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.GeneralPieces
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Isotropy
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Lamination

namespace SteinbergRankThree.Surface.AtGeneric
open GaussianFoundations Maass RankTwoForms

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S₀ : Surface K 𝔾 Lam.Point} (X : S₀.AtGeneric)

theorem isotropic (h : S₀.frames = Lam.frames K) : X.v.Isotropic := (X.rotates h).turns.isotropic

theorem addsOrders (h : S₀.frames = Lam.frames K) : X.v.AddsOrders := (X.rotates h).turns.addsOrders

end SteinbergRankThree.Surface.AtGeneric
