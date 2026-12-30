import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.RationalApproximation.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rationality.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Main

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations Maass

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ]

theorem Setting.thickPoints (R : v.Setting Φ) (f : R.HasFractions) (g : R.HasGrowth) (k : v.Corrects) (i : v.Isotropic) (o : v.AddsOrders) :
    R.ThickPointsRational :=
  R.thickPoints_of_imitations (R.hasImitations (R.hasPads f k g) (R.hasIsolation (R.hasEquations i o) f) f)

end SteinbergRankThree.Surface.Var
