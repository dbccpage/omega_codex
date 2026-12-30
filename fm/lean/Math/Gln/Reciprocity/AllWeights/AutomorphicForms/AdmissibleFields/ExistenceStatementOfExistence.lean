import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.WeakTransfers
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ExistenceEquivalence
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.CuspFormOfStandard

theorem ReciprocityAllWeights.AdmissibleFields₃.claim_of_existence (h : ∀ (F : Type) [Field F] [NumberField F], GeneralLinearForms.AdelicTransferComparison.AlmostEverywhereInductionTransfer ℚ F → GeneralLinearForms.AdelicTransferComparison.UnramifiedBaseChangeTransfer ℚ F →
    ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F) : ReciprocityAllWeights.AdmissibleFields₃.Claim := ReciprocityAllWeights.AdmissibleFields₃.toClaim GeneralLinearForms.AdelicTransferComparison.cusps ReciprocityAllWeights.RankinSelbergTransfers.galTo h
