import Gln.GaussianModel.RankTwo.Points.Consequences
import Gln.GaussianModel.RankTwo.Points.Grid.Existence
import Gln.GaussianModel.RankTwo.Heights.Sizes.ExplicitLegs
import Gln.GaussianModel.RankTwo.Heights.Sections.Main
import Gln.GaussianModel.RankTwo.Heights.Frames.Main
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.ConcreteSurfaceFit
import Gln.GaussianModel.RankTwo.Heights.Exponents.Main
import Gln.GaussianModel.RankTwo.Heights.Poles.Main
import Gln.GaussianModel.RankTwo.Heights.GaussPoints.Main

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ}
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y}
  {j : SitedFieldEmbedding S.const.lin E} {𝒢 : Ground Q R j} {F : Far W}

structure Ground.AtPrime.Ready (𝒜 : 𝒢.AtPrime F) : Prop where
  typical : F.IsTypical R ((𝒜.emb 0).comp j)
  gauss : Gauss.Rules (F.sample R ((𝒜.emb 0).comp j)) F.gauss
  near : Heights.Complete.Near.Rules (F.sample R ((𝒜.emb 0).comp j)) F.surface
  symmetric (e : PointExpr S.const.lin (Unit ⊕ Unit) 1) : F.Symmetric Y.toRules ((𝒜.emb 0).comp j) e

variable (Q R) in
theorem typical_ready [HasCopies L] (same : ∀ p, Θ.primes.div p = W.primes.div p) (moves : Y.Faithful) : ∃ j : SitedFieldEmbedding S.const.lin (IteratedFunctionField Θ),
    ∀ᶠ F in typicalFar W, F.IsFine → ∃ 𝒢 : Ground Q R j, 𝒢.toGerms = IteratedFunctionField.germs Q ∧ ∃ 𝒜 : 𝒢.AtPrime F, 𝒜.Ready := by
  refine (Main.atPrime R Q same moves).imp fun j h => ?_
  filter_upwards [h, Main.gaussRules R Q same, Main.nearRules R Q same moves, (Main.symmetries R Q same).fine] with F h g n s fine
  obtain ⟨𝒢, e, 𝒜, t⟩ := h fine
  exact ⟨𝒢, e, 𝒜, t, g _ t.embeds, n _ t.embeds, fun e => s fine _ t.embeds e⟩

namespace Ground.AtPrime.Ready
variable {𝒜 : 𝒢.AtPrime F} (h : 𝒜.Ready) (l : (0 : ℝ) < 1)

abbrev legs : Legs S j := 𝒜.legs h.typical.generic_gauss l

variable [HasCopies L]

theorem fits : (h.legs l).Fits F.surface := 𝒜.fits h.typical.fits

theorem hasSeeds : (h.legs l).HasSeeds :=
  Exponents.hasSeeds (𝒜 := 𝒜) (g := h.typical.generic_gauss) rfl h.typical.finiteDegrees h.typical.separate_const h.symmetric

theorem exists_sections : ∃ C, (h.legs l).Sections C ∧ (h.legs l).HasBases := 𝒢.sections 𝒜.unit_pos (h.legs l) rfl rfl rfl fun u _ _ _ => 𝒜.excMod_emb u

theorem hasBases : (h.legs l).HasBases := (h.exists_sections l).choose_spec.2
theorem hasFrames : (h.legs l).HasFrames := Legs.hasFrames (h.fits l) (h.hasBases l)
theorem hasMultipliers : (h.legs l).HasMultipliers := Legs.hasMultipliers (h.fits l) (h.hasBases l)
theorem hasSpectators : (h.legs l).HasSpectators := Legs.hasSpectators (h.fits l) (h.hasBases l)
theorem hasPoles : (h.legs l).HasPoles := Legs.hasPoles (plainFlat S j) (h.hasBases l) (h.hasFrames l)
theorem hasGauss : (h.legs l).HasGauss := Legs.hasGauss (h.hasBases l) (Legs.seesPoints (h.fits l)) h.gauss

theorem hasExponents : (h.legs l).HasExponents :=
  have ⟨_, s, b⟩ := h.exists_sections l
  Exponents.hasExponents (h.hasFrames l) b s (h.hasSeeds l)

end RankTwoForms.Heights.Ground.AtPrime.Ready
