import Gln.Reciprocity.AllWeights.Assembly.MainTheorems.ConditionalReciprocity
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Theorems

theorem ReciprocityAllWeights.ClosingAll.semisimple (base : ReciprocityAllWeights.ReciprocityHypotheses) (seam : ReciprocityAllWeights.ExactInductionAndTransfers) :
    ReciprocityAllWeights.FrobeniusSemisimplicity₂.FrobeniusSemisimplicity ∧ ReciprocityAllWeights.FrobeniusSemisimplicity₂.ForTateTwists ∧ ReciprocityAllWeights.FrobeniusSemisimplicity₂.StrongCompatibility ∧ ReciprocityAllWeights.FrobeniusSemisimplicity₂.StrongIndependence := by
  obtain ⟨_, _, _⟩ := ReciprocityAllWeights.ClosingBase.classes base seam
  exact ReciprocityAllWeights.FrobeniusSemisimplicity₂.all_of
