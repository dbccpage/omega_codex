import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus

namespace GaussianFoundations.SlidingFunctions.Tower
open GaussianFoundations.Motives
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) [Values T] [HasReadings L]

include T

theorem hasIntegerTraces : IntegerTraces := T.integerTraces fun ℓ _ M _ h =>
  let ⟨R, ⟨c⟩⟩ := exists_lead L ℓ
  have := weakBound T c h
  ⟨R, c, Classical.arbitrary _, weakBox T c _⟩

theorem hasRelations : Relations :=
  have := T.hasIntegerTraces.facts
  Relations.main T fun ℓ _ => let ⟨R, ⟨c⟩⟩ := exists_lead L ℓ; ⟨R, c, fun _ h B => have := ladder T c h; box_theorem T c B⟩

theorem hasWeights [Thick T] : Weights := by
  have := T.hasIntegerTraces.facts
  have := T.hasRelations
  refine .of T fun ℓ _ => ?_
  obtain ⟨R, ⟨c⟩⟩ := exists_lead L ℓ
  refine ⟨R, c, Relations.tate T c fun _ h B => have := ladder T c h; box_theorem T c B, fun S M o t => ?_⟩
  have h : M.Integral := IntegerFacts.integral o t
  have B : Frame M := Classical.arbitrary _
  have := ladder T c h
  have := box_theorem T c B
  exact ⟨inferInstance, inferInstance, T.noSpikes c B h⟩

end GaussianFoundations.SlidingFunctions.Tower
