import Gln.GaussianModel.RankTwo.TameSystems.Defs

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)}

variable (𝓕) in
structure Converges (X : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓕.Rational X
  term : ∀ᶠ n in 𝓕.𝒰, (𝓕.term n).family.Rational fun _ => X n
  tendsto (i) : Tendsto (fun n => (𝓕.term n).family.deg (fun _ => X n) i / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.deg X i))

end
end Maass.Varieties
