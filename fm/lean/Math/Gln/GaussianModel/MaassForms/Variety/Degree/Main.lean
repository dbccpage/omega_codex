import Gln.GaussianModel.MaassForms.Variety.Degree.Boxes
import Gln.GaussianModel.MaassForms.Variety.Hull.Main

namespace Maass.Varieties
open GaussianFoundations

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {X Y : ∀ n, Sys (Ω n)}

theorem Rational.of_mul (h : 𝓕.Rational (X * Y)) (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Rational X := (incl_mul x y).rational x h

end Maass.Varieties
