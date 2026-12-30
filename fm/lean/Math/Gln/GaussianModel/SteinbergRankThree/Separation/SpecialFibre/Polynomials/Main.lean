import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.CoordinateFunctions
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.GenericRank.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Bezout.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.ProductValues.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Model.FieldIndependence

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Maass

variable [Datum] {Z : GaussianFoundations.Flow} {W : Weil Z} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [Complete K] [IsRich K]
  {ρ : Action Z M} {j : SitedFieldEmbedding M K}

theorem Coords.IsPolynomial.isAlgebraic {𝒞 : Coords K} (h : 𝒞.IsPolynomial) : 𝒞.IsAlgebraic := ⟨h.even_sup, h.bezout, h.rk_sup_products_le⟩

theorem Seed.isAlgebraic [AdicAction σ K] (𝒮 : Seed W ρ j) : 𝒮.coords.IsAlgebraic := 𝒮.isPolynomial.isAlgebraic.of_map 𝒮.isPolynomial.bezout_all

end SteinbergRankThree.Separation
