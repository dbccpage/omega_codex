import Gln.GaussianModel.RankTwo.TameSystems.Defs

namespace Maass.Varieties
open GaussianFoundations
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] (𝓕 : Varieties Ω (Fin 2)) (X : ∀ n, Sys (Ω n))

structure Spread (w : ℝ) : Prop where
  rational : 𝓕.Rational X
  le : SquaresLe (fun u => ∑ i, 𝓕.upper X i u) (∑ i, 𝓕.deg X i ^ 2 + w)

def meanUpper (c : Fin 2 → ℝ) (u : ℝ) : ℝ := ∑ i, 𝓕.upper X i (u * c i) / (2 * c i)

end
end Maass.Varieties
