import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.Statement
import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.Statement

theorem ReciprocityAllWeights.transfers_and_induction_overEveryField (h : ReciprocityAllWeights.ExactInductionAndTransfers) : FontaineMazurTheory.TransfersOverEveryField ∧ ReciprocityAllWeights.InductionOverEveryField :=
  ⟨⟨fun F _ => h.1 FontaineMazurTheory.Automorphy.Parameters.rationals F _, fun F _ _ => (h.2.1 ℚ F).1, fun F K _ _ _ _ _ => (h.2.1 F K).2, h.2.2⟩,
    fun F K _ _ _ _ _ => (h.2.1 F K).1⟩

theorem ReciprocityAllWeights.everyField_and_pure_of_fromTransfers (main : ReciprocityAllWeights.FromTransfers) (h : ReciprocityAllWeights.ExactInductionAndTransfers) : ReciprocityAllWeights.EveryField ∧ ReciprocityAllWeights.PureOverEveryField :=
  main (ReciprocityAllWeights.transfers_and_induction_overEveryField h).1 (ReciprocityAllWeights.transfers_and_induction_overEveryField h).2
