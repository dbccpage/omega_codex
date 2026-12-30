import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.Purity
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.SiegelSatakeData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.BlockIwasawa
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.LatticeMonomialCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.SatakeHeckeRoots
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Branching.VanishingIdealSums
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.MonomialCohomologyMap
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Branching.BlockLevels
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.MatrixBlocks
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.HighestWeightDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.MultiplicativeBlockFactor
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Branching.IdempotentLifting
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Branching.ReductionAndFlags
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.RegularityAndLimit
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.EigenclassGeneralLevel
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.SenOperatorBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
section
namespace NonPolarizableAndCovers.J
theorem ext_holds : Ext :=
  ⟨WeightedShifting.altCoh_holds, WeightedShifting.SatakeSiegelData.satLg, WeightedShifting.locIw_holds, WeightedShifting.nilI_holds, WeightedShifting.actG_holds, AutomorphicCohomology.pureSat_holds, AutomorphicCohomology.cohIso_holds,
    AutomorphicCohomology.resAct_holds, AutomorphicCohomology.highestWeightDecomposition_holds, AutomorphicCohomology.a2i_holds, IntegralDuality.bdK, IntegralDuality.baseCh_holds, IntegralDuality.finTop_holds, IntegralDuality.shP, IntegralDuality.partGL, IntegralDuality.generalLinear_geometricData, IntegralDuality.pullS,
    IntegralDuality.congruenceTorsionFree_holds₂, IntegralDuality.cohV, IntegralDuality.psepV, IntegralDuality.locP_holds⟩
end NonPolarizableAndCovers.J
end
section
namespace NonPolarizableAndCovers.J
theorem unipotentCrossedHomAtLevel_holds : UnipotentCrossedHomAtLevel :=
  ParabolicLatticeAssembly.unipotentCrossedHomAtLevel_of ParabolicBlockLatticeData.faceGroupLeviProjection_holds ParabolicBlockLatticeData.denseW_holds (crC_of_idempotent_thEx_latticeBasis idempotent_existence_holds thEx_holds latC_holds) ParabolicBlockLatticeData.unipotentCoordinateLattice_holds
theorem nonPolarizableStatements_holds : NonPolarizableStatements :=
  ⟨nSt_holds, genericLocusProperties_holds, genP_holds, virtualTracesFromGaloisPoints_holds, faceVanishingWithCoefficients_holds, productAnnihilationWithCoefficients_holds, coefficientDevissage_holds, levelBasicProperties_holds, branching_holds, algebraicLatticeClosure_holds,
    decompositionOfHighestWeight_holds, unipotentCrossedHomAtLevel_holds, flagW_holds, twI_holds, parabolicAnnihilationOfInputs_holds, boundaryVirtualTraceInduction_holds, fullLevelVirtualTraceOfIntegral_holds, virtualTraceRankInduction_holds, eigenclassExistenceOfInputs_holds, auxiliary_statement_holds₈⟩
theorem dsB_of_interiorClasses (s : Prop) (h : ∀ n, 0 < n → InteriorClassesShiftFamilies s n) : DsB s := dsB_of_statements_of_interiorClasses nonPolarizableStatements_holds ext_holds s h
theorem geoN0_of_interior_regular_limit (s : Prop) (h : ∀ n, 0 < n → InteriorClassesShiftFamilies s n) (r : PolarisedRegularInWeightBox s) (l : AlgebraLimitTheorem s) : ConstituentsRegularOverGoodField s :=
  geometricRegularOfLimit_holds s UnitaryTraceFormula.pLC FramedDeformation.CrystallineBox.tQs_holds etaWithGaloisCharacterExists_holds (dsB_of_interiorClasses s h) r l
theorem geoB0_of_interior_box_limit (s : Prop) (h : ∀ n, 0 < n → InteriorClassesShiftFamilies s n) (r : PolarisedBoxAtPlace s) (l : BoxLimitTheorem s) : GeoB0 s :=
  geometricBoxOfLimit_holds s UnitaryTraceFormula.pLC FramedDeformation.CrystallineBox.tQs_holds etaWithGaloisCharacterExists_holds (dsB_of_interiorClasses s h) r l
end NonPolarizableAndCovers.J
end
