import Gln.GaussianModel.MaassForms.TwoLegs.Covers.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Defs

namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Integers NumberField
open GaussianFoundations.Ideles (Place pnorm primeClass)

class SplitFrobenius : Prop where
  out {F : Type} [Field F] [NumberField F] {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow}
    {N : Cover Θ Z} {ℓ p : ℕ} (A : Artin F N ℓ) (x : CoverPoint N Ω) {z : Z} :
    Module.finrank ℚ F = 2 → p.Prime → Splits F p → Z.HasLength x.periods (Real.log p) → z ∈ x.periods → Z.pos z = Real.log p →
      ∃ 𝔭 : Place F, pnorm 𝔭 = p ∧ ∃ u ∈ unitsAt F p, (z, primeClass 𝔭 * u) ∈ A.rel

end Maass.Legs
