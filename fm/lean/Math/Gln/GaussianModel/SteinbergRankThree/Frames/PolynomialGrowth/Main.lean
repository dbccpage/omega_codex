import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.LeafwiseHolderContinuity
import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.Main

namespace SteinbergRankThree.GenericPointFieldData
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀)

theorem hasGrowth [R.v.Pointed] : R.symmetries.HasGrowth := Surface.Var.Symmetries.HasDenseSteady.hasGrowth R.hasSteady hasBalls

end SteinbergRankThree.GenericPointFieldData
