import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PadicFields
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.Main
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.NumberFieldPlaces
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.JordanHolder

set_option maxHeartbeats 200000

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem weightMonodromyForVarieties : WeightMonodromyForVarieties :=
  ⟨localConstancy, fun del => ⟨fun k _ X f d hf ℓ _ i => ⟨exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i, fun r ρ h =>
    ⟨(del k X f d hf ℓ i r ρ h).isPureAway (h.continuous hf.sp), (del k X f d hf ℓ i r ρ h).isPureAbove (h.continuous hf.sp)⟩⟩,
    overPAdicFields del, fun eleven k _ X f d hf ℓ _ i r ρ h => ⟨exists_isSemisimplification (h.continuous hf.sp),
      fun _ ss => (del k X f d hf ℓ i r ρ h).semisimplified eleven ss⟩⟩⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
