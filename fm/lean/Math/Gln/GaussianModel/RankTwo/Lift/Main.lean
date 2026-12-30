import Gln.GaussianModel.RankTwo.GlobalSurface
import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.Main
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Main
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.Main
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Main
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.Main
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Main
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.PrimeSequence
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.GluedTranslates

namespace RankTwoForms
open Lift Heights

theorem Stage.hasSeries (X : Stage) {t d} (depths : Arithmetic.Depths t d) : Lift.Near.HasSeries X.Q X.R t d := by
  have := X.Q.hasMembers X.same X.Y
  refine (Near.hasReference (Q := X.Q) (R := X.R) zero_lt_one X.same X.moves (.of_forall fun _ _ _ _ _ r => ?_)).hasSeries (Points.Main.hasNets X.R X.Q X.same) X.same depths
  obtain ⟨_, sections, bases⟩ := r.exists_sections zero_lt_one
  have frames := r.hasFrames zero_lt_one; have seeds := r.hasSeeds zero_lt_one
  have twisted := twistedBlocks.hasTwisted (Legs.hasKits (r.fits zero_lt_one) bases) frames (Exponents.hasSeparatingSections_of_even frames bases sections seeds.even) sections
  exact Near.hasLift (Fixed.hasFixed twisted bases frames (r.hasMultipliers zero_lt_one) seeds le_rfl zero_lt_one) r.typical.poised seeds

theorem Stage.near (X : Stage) : X.Near := fun 𝒦 _ _ _ top depths type =>
  have := X.Q.hasMembers X.same X.Y
  (X.hasSeries depths).nearSide X.same top depths 𝒦 type

end RankTwoForms
