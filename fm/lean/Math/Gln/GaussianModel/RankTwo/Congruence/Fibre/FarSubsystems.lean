import Gln.GaussianModel.RankTwo.Congruence.Fibre.Main
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.LargePrime
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Main
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.UniformFrameSequence
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.RuzsaBound
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.ExactFrames
import Gln.GaussianModel.RankTwo.Points.Consequences
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.AbsorptionInvariance

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Planes Heights Filter Points
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) (j : SitedFieldEmbedding S.const.lin E)

theorem typical_hasPairs (same : ∀ p, Θ.primes.div p = W.primes.div p) (moves : Y.Faithful) :
    ∀ᶠ F : Points.Far W in typicalFar W, ∀ [F.Principal] {𝒢 : Heights.Ground Q R j} (𝒜 : 𝒢.AtPrime F) (h : (𝒜.huge 𝒜.good.generic_gauss).Fits F.surface) {𝓒},
      (∀ N : Integers.Piece S, N.HasFrames Y ((𝒜.emb 0).comp j) 𝓒) → Integers.HasModels Y F ((𝒜.emb 0).comp j) 𝓒 → ∀ f, HasPairs S Y h.frames f := by
  have := Points.Main.reciprocal Y Q same
  have q := Points.Main.hasQuadrics R Q same moves
  filter_upwards [typical_rules (Q := Q) (j := j) R same q, typical_fibres Q R j same q, Points.Main.typical R Q same moves, Points.Main.nearRules R Q same moves]
  intro F rules fibres typical near _ 𝒢 𝒜 h 𝓒 frames models
  have t := typical _ 𝒜.good.embeds
  have : Heights.Complete.Counted F.surface := ⟨fun 𝒰 => have ⟨_, p, m, _, l, _⟩ := Component.claims F.surface 𝒰; ⟨p, m, l⟩⟩
  have pad u := padded (h.frames_algebraic.turn t.fits u) ((near _ 𝒜.good.embeds).turn u) (t.isSkew.shares_gauss.twist t.generic_gauss _) h.frames_blocks
    (h.frames_absorbsBoth.turn t.fits u)
  exact (hasLeads 𝒜 rfl t.fits (fun _ _ => le_rfl) (rules 𝒜 h.frames h fun _ _ => rfl).steady (fibres 𝒜 h) (Padded.absorbs pad t.generic_gauss) frames models).hasPairs

end RankTwoForms.Congruence.Fibre
