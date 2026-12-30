import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.AllPlaces
import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Spikes
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Main

namespace GaussianFoundations.SlidingFunctions
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) [Averaging L] [Thick T] [Box T c B]

instance Tower.maximum : Maximum T c B := Max.maximum T c B

include c B

theorem Tower.noSpikes (h : M.Integral) : TraceLocalUpperBound T M := Max.noSpikes T c B h.trace inferInstance

theorem Tower.everyPrime [Space T c M] : EveryPrime T c M := Max.everyPrime T c B

end GaussianFoundations.SlidingFunctions
