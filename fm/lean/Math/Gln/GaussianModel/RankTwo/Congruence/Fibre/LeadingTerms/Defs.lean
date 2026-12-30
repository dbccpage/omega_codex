import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations Maass Component Heights.Complete Filter
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝓢 : Surface K P)

structure Presents (X : Frame K P) (M : K.Mod Unit) (A : P → K.Sub Unit) where
  φ : K.Map Unit Unit
  bijective : Function.Bijective φ
  act : φ.act X.lat = M
  kernel : ∀ᶠ z in 𝓢.w.ae ⊔ 𝓢.g.ae, X.kernel z = φ.preimage (A z)

end RankTwoForms.Congruence.Fibre
