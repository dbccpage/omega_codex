import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.Statement
import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.InductionBaseChangeTensor

theorem ReciprocityAllWeights.transferHypotheses_of_everyFieldStatement (h : ArtinAllFields.EF.Head) : ReciprocityAllWeights.ExactInductionAndTransfers :=
  ⟨fun k K _ _ => ReciprocityAllWeights.exactInduction_of_head h k K, fun F K _ _ _ _ _ => ReciprocityAllWeights.induction_baseChange_of_head h F K,
    fun F _ _ => ReciprocityAllWeights.tensor_of_head h F⟩
