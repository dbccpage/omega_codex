import Gln.GaussianModel.MaassForms.Variety.Divisor.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [DecidableEq ι] {N : ∀ n, Sys (Ω n)}

theorem exists_fractions (h : 𝓕.Bounded N) : ∃ B, 𝓕.AreFractions N B :=
  (Fractions.exists_steps h).imp fun _ b => Fractions.areFractions h b.1 b.2

end
end Maass.Varieties
