import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.DenseCharacters
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.FactorProduct
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.RamifiedFactor
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.RealFactor
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.ThetaSeries.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.GlobalEquation.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.Main

namespace SteinbergRankThree.Analysis.Standard

instance hasStandard [Datum] : HasStandard where
  central := HasTheta.central
  series {f _} h l := by
    obtain ⟨T, γ, s, c, p⟩ := exists_local h
    exact Factors.exists_series ⟨T, γ, c, p, fun v m => Local.Solves.deep (v := v) (s (.inl v) (by simpa [placesWithInfinite])),
      fun w => Local.Solves.real (w := w) (s (.inr w) (by simp [placesWithInfinite]))⟩ (HasTheta.le f) (HasTheta.unitary f) l

end SteinbergRankThree.Analysis.Standard
