import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SemisimpleDecomposition
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.FormsOnIsotypicSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.AdjointGramMatrix
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.Transvections
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.NilpotentElements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.ChangeOfBasis
section

namespace DeRhamReciprocity
namespace BlockTriangularFiltration

theorem existsFormAdaptedFlag_holds : ExistsFormAdaptedFlag :=
  CompositionFiltration.compF_of FiltrationRefinement.basF_holds PerpInvariant.perpInv_holds BlockIdentityTriangular.vTri_holds
    FormEntryVanishing.vVan_holds RefinedFormDeterminant.vDet_holds (FiltrationRefinement.vIrrF_of_perp PerpInvariant.perpInv_holds)

end BlockTriangularFiltration

namespace FlagRescalingStatements

theorem existsStableSelfDualFlag_holds : ExistsStableSelfDualFlag := existsStableSelfDualFlag_of_compF BlockTriangularFiltration.existsFormAdaptedFlag_holds

end FlagRescalingStatements
end DeRhamReciprocity

end
section

namespace DeRhamReciprocity
open WitnessLinearAlgebra

theorem WitnessLinearAlgebra.pairEx_holds : PairEx := PairingExistence.pairEx

theorem WitnessLinearAlgebra.pairMove_holds : PairMove := PairingTransport.pairMove

theorem AdjointMatrixExistence.adMat_holds : AdjointMatrixExistence.AdMat := AdjointMatrixConstruction.adMat

theorem wBig_of (hA : BurnsideAdjointTraceZero) (hG : AdGram) : BigImageHasWitnesses := AdjointBigImageWitness.wBig hA hG

theorem wPol_of (hB : BurnsideGramBasis) (hC : GramCasimirIdentity) : PolarisationSignInherited :=
  PolarisationWitness.wPol hB hC WitnessLinearAlgebra.pairEx_holds WitnessLinearAlgebra.pairMove_holds

end DeRhamReciprocity

end
section

namespace DeRhamReciprocity
theorem nFe_holds : NFe := LatticeRescalingAssembly.nFe_of_stableSelfDualFlag_sdL_unifB FlagRescalingStatements.existsStableSelfDualFlag_holds
  (SelfDualLattice.selfDualLattice_of_midpoint SelfDualLattice.midSdL_holds) FlagRescalingStatements.uniformBoundBelowOne_holds
theorem sSe_holds : SSe := LatticeRescalingAssembly.semisimpleReduction_of_flag_of_uniformBound FlagRescalingStatements.existsFlagGradedSemisimple_holds FlagRescalingStatements.uniformBoundBelowOne_holds
theorem latticesWithEqualReductions_false : LatticesWithEqualReductions False := sSa_holds.1 bNc_holds sSe_holds
theorem latticesWithEqualReductions_true : LatticesWithEqualReductions True := sSa_holds.2 bNc_holds nFu_holds nFe_holds
theorem latticesWithEqualReductions_holds (b : Prop) : LatticesWithEqualReductions b := by
  by_cases h : b
  · rw [eq_true h]; exact latticesWithEqualReductions_true
  · rw [eq_false h]; exact latticesWithEqualReductions_false
theorem wBig_holds : BigImageHasWitnesses :=
  wBig_of (WitnessLinearAlgebra.burnsideAdjointTraceZero_of AdjointMatrixExistence.adMat_holds) (WitnessLinearAlgebra.adGram_of AdjointMatrixExistence.adMat_holds)
theorem wPol_holds : PolarisationSignInherited := wPol_of WitnessLinearAlgebra.burnsideGramBasis_holds WitnessLinearAlgebra.gramCasimirIdentity_holds
end DeRhamReciprocity
end
