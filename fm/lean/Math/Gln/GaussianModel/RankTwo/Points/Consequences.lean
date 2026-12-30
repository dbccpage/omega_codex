import Gln.GaussianModel.RankTwo.Points.TypicalPrime
import Gln.GaussianModel.RankTwo.FatPointMass.ClusterExistence
import Gln.GaussianModel.RankTwo.FatPointMass.Main
import Gln.GaussianModel.RankTwo.Heights.GaussPoints.TypicalPlace
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.TypicalPlace
import Gln.GaussianModel.RankTwo.Heights.Sizes.Main

namespace RankTwoForms.Points.Main
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y) {Θ : Integers.Theta L} (Q : Square Θ) (same : ∀ p, Θ.primes.div p = W.primes.div p) (moves : Y.Faithful)

variable {R} in
theorem _root_.RankTwoForms.Points.Far.IsTypical.fits {F : Far W} {f} (h : F.IsTypical R f) : F.surface.Fits (F.sample R f) := h.toIsGood.fits h.columns h.blocks

include R Q same

theorem gaussRules : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → Heights.Gauss.Rules (F.sample R f) F.gauss := by
  have := Q.hasMembers same Y; have := reciprocal Y Q same
  filter_upwards [Heights.Gauss.typical_rules R Q same, typical_isGeneric R] with F h g f e using h f e (g f e)

include moves

theorem nearRules : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → Heights.Complete.Near.Rules (F.sample R f) F.surface := by
  have := Q.hasMembers same Y
  filter_upwards [Heights.Complete.Near.typical_rules R Q same, typical R Q same moves] with F h t f e using h f e (t f e).fits

theorem atPrime : ∃ j : SitedFieldEmbedding S.const.lin (Heights.IteratedFunctionField Θ), ∀ᶠ F in typicalFar W, F.IsFine →
    ∃ 𝒢 : Heights.Ground Q R j, 𝒢.toGerms = Heights.IteratedFunctionField.germs Q ∧ ∃ 𝒜 : 𝒢.AtPrime F, F.IsTypical R ((𝒜.emb 0).comp j) := by
  have := Q.hasMembers same Y
  refine (Heights.typical_atPrime Q R same (hasQuadrics R Q same moves) (sameLaw Y Q same)).imp fun j h => ?_
  filter_upwards [h, typical R Q same moves] with F h t fine
  obtain ⟨𝒢, e, ⟨𝒜⟩⟩ := h fine
  exact ⟨𝒢, e, 𝒜, t _ 𝒜.good.embeds⟩

theorem hasClusters : Mass.HasClusters S := .of_quadrics (hasQuadrics R Q same moves) (symmetries R Q same)

theorem hasMass : S.HasMass := (hasClusters R Q same moves).hasMass

theorem hasColength : Mass.HasColength S := (hasClusters R Q same moves).hasColength

end RankTwoForms.Points.Main
