import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Gluing
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.DomainImages
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Runge

namespace SteinbergRankThree.Half
open scoped NNReal

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 : Coef} {ρ : P → ℝ≥0}

theorem Nef.comp (h : Nef 𝕜 ρ) {φ : Q → P} (k : IsFn 𝕜 φ) : Nef 𝕜 fun z => ρ (φ z) := fun R =>
  let ⟨R', l⟩ := k.exists_mapsTo R; (h R').comp k l

end SteinbergRankThree.Half
