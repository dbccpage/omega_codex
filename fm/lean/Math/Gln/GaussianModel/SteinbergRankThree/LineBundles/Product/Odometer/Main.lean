import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.TorusLabel
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.DimensionMonomial
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.DimensionMultiplicative

namespace SteinbergRankThree.Bundles.Torus
open GaussianFoundations Maass RankTwoForms Half Lam

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem exists_rdim_sections_eq_mul (L : Lam.Label K Clˣ Period Odometer) : ∃ c > (0 : ℝ), ∀ w > 0, realModuleDim₂ (L.sections (Torus.polarisation.cocycle w)) = c * w := by
  simpa only [show Fintype.card (Var Clˣ) = 1 from rfl, pow_one] using L.exists_realModuleDim_sections_eq Torus.polarisation

end SteinbergRankThree.Bundles.Torus
