import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Main
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.Main

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ}
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y}
  {j : SitedFieldEmbedding S.const.lin E} {𝒢 : Ground Q R j} {F : Far W} {𝒜 : 𝒢.AtPrime F}

theorem Ground.AtPrime.Ready.main (h : 𝒜.Ready) (same : ∀ p, Θ.primes.div p = W.primes.div p) :
    (𝒜.withFrames (h.fits one_pos).frames).HasModules R Θ :=
  have := Q.hasMembers same Y
  have ⟨_, s, b⟩ := h.exists_sections one_pos
  h.hasModules (Legs.hasPresentations (𝓛 := h.legs one_pos) (h.fits _) le_rfl one_pos s b (h.hasMultipliers _) (h.hasPoles _) (h.hasGauss _)
    (h.hasExponents _) (Legs.hasExactBlocks (h.fits _) (h.hasFrames _)) (Thick.embAt_principalPosition 𝒜))

end RankTwoForms.Heights
