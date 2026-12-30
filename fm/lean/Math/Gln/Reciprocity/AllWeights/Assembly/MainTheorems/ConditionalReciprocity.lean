import Gln.Reciprocity.AllWeights.Assembly.MainTheorems.ReciprocityFromHypothesisClasses
import Gln.Reciprocity.AllWeights.Assembly.MainTheorems.BaseHypotheses
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.GoodPlaces
import Gln.Reciprocity.FontaineMazur.Conclusions.EllipticCurves
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.Main

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Parameters

theorem ReciprocityAllWeights.ClosingBase.classes (base : ReciprocityAllWeights.ReciprocityHypotheses) (seam : ReciprocityAllWeights.ExactInductionAndTransfers) : Borrowed ∧ Correspondence ∧ Modularity :=
  ⟨⟨Fields.monomialArtin_of_towers base.1, base.2.1, fun E _ _ _ _ => seam.2.1 ℚ E⟩, ⟨base.2.2.1, base.2.2.2.1⟩, ⟨base.2.2.2.2.1, base.2.2.2.2.2⟩⟩

theorem ReciprocityAllWeights.ClosingBase.reciprocity (base : ReciprocityAllWeights.ReciprocityHypotheses) (seam : ReciprocityAllWeights.ExactInductionAndTransfers) (claim : GeneralLinearForms.InfinitesimalCharacterComparison.Claim) :
    ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity ∧ ReciprocityAllWeights.CorrespondenceIsUnique ∧ ReciprocityAllWeights.GaloisAwayFromEll.AwayFromEll ∧ ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic ∧ ReciprocityAllWeights.LocalGlobalCompatibility.Untwisted ∧ ReciprocityAllWeights.LocalGlobalCompatibility.GoodPlaces := by
  obtain ⟨_, _, _⟩ := ReciprocityAllWeights.ClosingBase.classes base seam
  have h := ReciprocityAllWeights.ClosingPre.reciprocity seam claim
  exact ⟨h.1, ReciprocityAllWeights.correspondenceIsUnique, h.2, ReciprocityAllWeights.ClosingPre.fromReciprocity_and_untwisted.1 seam h.1 FontaineMazurTheory.hodgeTateWeightsDescend, ReciprocityAllWeights.ClosingPre.fromReciprocity_and_untwisted.2,
    ReciprocityAllWeights.LocalGlobalCompatibility.goodPlaces_of base.2.2.1⟩

theorem ReciprocityAllWeights.ClosingBase.everyField (base : ReciprocityAllWeights.ReciprocityHypotheses) (seam : ReciprocityAllWeights.ExactInductionAndTransfers) : ReciprocityAllWeights.EveryField ∧ ReciprocityAllWeights.PureOverEveryField := by
  obtain ⟨_, _, _⟩ := ReciprocityAllWeights.ClosingBase.classes base seam
  exact ReciprocityAllWeights.ClosingPre.everyField seam
