import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.RefinementRoots
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.RankReduction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Main
import Gln.Reciprocity.RegularWeight.TraceFormula.IwahoriPlace.LocalTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Main
import Gln.Reciprocity.RegularWeight.FieldTheory.AuxiliaryFields.ImaginaryQuadraticCompositum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.BigImageBaseChange
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.FrobeniusPolynomialsLattice
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.CliffordPrimeRank
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.SenPolynomialScalar
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.NoSelfTwist
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SphericalUnramifiedCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.KroneckerLeftMultiplication
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.MatrixEntryBounds
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.GelfandFormula
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.UnipotentInertia
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
open UnitaryTraceFormula

theorem fieldSelection_second_holds : FsI2 := EichlerShimuraIwahori.finiteSlopeIwahoriRefinedOfInputs_holds₂ localInputs hL0 localTraceProperties_holds gPK cAR locc' NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds iwahori_local_statement_holds iwDim
theorem polIw_of (s : UnitaryTraceFormula.TwistedSpectralExpansion) (hE : EichlerShimuraIwahoriAnyRank) (hA : SolubleBaseChangeStatements.SolubleBaseChangeApproximant) (hR : ∀ (p : ℕ) [Fact p.Prime], RegularElementStatements.RegInf p)
    (hI : IwahoriCharpolyStatements.ApproximantIrreducible) (hG : NonPolarizableAndCovers.GeoPol) : CharpolyFrobeniusIwahori :=
  polOfM hE FramedDeformation.IwahoriSelfPatching.multiplicitiesOfEichlerShimura_holds esAll (supercuspidalBaseChange_of_lattice_big hA (bcLat (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) conjugateSelfDualPolarisation_holds₃) (bcBig hG hR) iwahoriCharpoly_holds) hI (htReg_of hG)
    (charpolyIwahori_of_supercuspidalApproximant (iwahoriEigenvalueImplication_holds (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.key s) (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) locc' NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds iwahori_local_statement_holds) fieldSelection_second_holds
      (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) qF pLC conjugateSelfDualPolarisation_holds₃ (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) iwS iwahori_local_statement_holds (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) limP iwahoriCongruenceRelation_holds (IwahoriCongruenceAssembly.evI s) hE)

end EichlerShimuraIwahori
end
end
section
namespace EichlerShimuraIwahori
theorem regInf (p : ℕ) [Fact p.Prime] : RegularElementStatements.RegInf p := regularInfinityReduction_holds p (regLoc p) (subrepHasEigenbasis_holds p) (cyclotomicHodgeTateSplitting_holds p)
theorem eichlerShimuraIwahori_of_iwahoriModels (hA : V.IwahoriEichlerShimuraPackage) (hS : J.ShVarI) : EichlerShimuraIwahoriAnyRank := IwahoriCongruenceAssembly.eichlerShimuraIwahori_holds Crystallinity.spec (iwahoriRelationWeightZeroOddRank_of hA hS LocalLanglandsCorrespondence.Top.coh)
theorem charpolyFrobeniusIwahori_of_eichlerShimura (hE : EichlerShimuraIwahoriAnyRank) (hI : IwahoriCharpolyStatements.ApproximantIrreducible) (hG : NonPolarizableAndCovers.GeoPol) : CharpolyFrobeniusIwahori :=
  polIw_of Crystallinity.spec hE (solubleBaseChangeApproximant_of_refinements iwahori_local_statement_holds sphUp) (fun p _ => regInf p) hI hG
end EichlerShimuraIwahori
end
