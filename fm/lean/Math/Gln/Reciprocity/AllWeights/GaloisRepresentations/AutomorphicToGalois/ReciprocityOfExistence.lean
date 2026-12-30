import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.Existence

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Parameters

variable [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity]

theorem ReciprocityAllWeights.GaloisAwayFromEll.reciprocity_of_claim (seam : ReciprocityAllWeights.ExactInductionAndTransfers) (claim : GeneralLinearForms.InfinitesimalCharacterComparison.Claim) (deRham : ReciprocityAllWeights.GaloisAwayFromEll.ArithmeticRepresentationsAreDeRham) :
    ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity := ReciprocityAllWeights.GaloisAwayFromEll.fromInputs_of seam (ReciprocityAllWeights.RankinSelbergTransfers.existence_of_claim claim) deRham

theorem ReciprocityAllWeights.GaloisAwayFromEll.awayFromEll_of_claim (seam : ReciprocityAllWeights.ExactInductionAndTransfers) (claim : GeneralLinearForms.InfinitesimalCharacterComparison.Claim) : ReciprocityAllWeights.GaloisAwayFromEll.AwayFromEll :=
  ReciprocityAllWeights.GaloisAwayFromEll.awayFromEll_of seam (ReciprocityAllWeights.RankinSelbergTransfers.existence_of_claim claim)
