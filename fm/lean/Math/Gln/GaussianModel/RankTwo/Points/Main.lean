import Gln.GaussianModel.RankTwo.Points.TypicalPrime
import Gln.GaussianModel.RankTwo.Points.Legs.CanonicalQuadrics
import Gln.GaussianModel.RankTwo.Points.FixedPoints.Main

namespace RankTwoForms.Points.Main
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y) {Θ : Integers.Theta L} (Q : Square Θ) (same : ∀ p, Θ.primes.div p = W.primes.div p)
include R Q same

theorem hasNets : HasNets S Y.toRules := by
  have := reciprocal Y Q same
  refine Fixed.hasNets_of (R := R) same ?_
  filter_upwards [embeds R Q same, typical_isGeneric R] with F ⟨f, e⟩ h using ⟨f, e, h f e⟩

theorem hasChosen (moves : Y.Faithful) : Arithmetic.HasChosen R (Canonical R) Θ := Points.hasChosen (hasQuadrics R Q same moves) same

end RankTwoForms.Points.Main
