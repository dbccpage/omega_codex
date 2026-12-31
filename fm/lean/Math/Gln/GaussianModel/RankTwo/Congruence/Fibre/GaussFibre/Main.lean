import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.Main
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Roots.Main
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.FrameBounds.Main
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Twist.Main
import Gln.GaussianModel.RankTwo.MainComponent.Main
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Main
import Gln.GaussianModel.RankTwo.Points.TypicalPrime

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Planes Heights Filter Points
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) (j : SitedFieldEmbedding S.const.lin E)

theorem typical_fibres (same : ∀ p, Θ.primes.div p = W.primes.div p) (quadrics : Points.HasQuadrics R) : ∀ᶠ F : Points.Far W in typicalFar W, ∀ [F.Principal] {𝒢 : Ground Q R j} (𝒜 : 𝒢.AtPrime F)
    (h : (𝒜.huge 𝒜.good.generic_gauss).Fits F.surface), Fibres h.frames := by
  have := Points.Main.reciprocal Y Q same
  filter_upwards [typical_rules (Q := Q) (j := j) R same quadrics] with F rules _ 𝒢 𝒜 h
  have : Heights.Complete.Counted F.surface := ⟨fun 𝒰 => have ⟨_, p, m, _, l, _⟩ := Component.claims F.surface 𝒰; ⟨p, m, l⟩⟩
  specialize rules 𝒜 h.frames h fun _ _ => rfl
  exact (cubes rules (twoStep _)).fibres rules.steady

end RankTwoForms.Congruence.Fibre
