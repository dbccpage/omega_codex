import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.DeRhamPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.Main
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.Oddness
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Main
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.PolarisedBlocks
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.Reduction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.CommonField
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.SemistableLifting
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.GenericTuples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.Existence
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.NonPolarisedBaseChange
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem liftingChangeOfWeightPure_of_changeOfWeight (t : ChangeOfWeight.T.LiftingWithWeightChange) : DeRhamReciprocity.LiftingChangeOfWeightPure :=
  NormFunctor.liftingChangeOfWeightPure_of_seeds t degreeShiftingLocalGlobalWeight_holds PeriodModule.atPWCr_holds galoisRepExistsConjUnramified_holds (ChangeOfWeight.nonPolarized_baseChange_of_galoisReps galM_false) FramedDeformation.CrystallineBox.algBox FramedDeformation.boxLaw_holds DeRhamReciprocity.frattini_avoidFieldKeepsJointImage_holds DeRhamReciprocity.avoidFieldsAndWitnesses_holds DeRhamReciprocity.potentiallyCrystallineLaws_holds
    NormFunctor.C.semistable_seed_holds NormFunctor.C.pure_seed_holds
theorem liftingWithMonodromyAtP_of_changeOfWeight (t : ChangeOfWeight.T.LiftingWithWeightChange) : SemistableCompatibility.T.LiftingWithMonodromyAtP :=
  SemistableCompatibility.liftingWithMonodromyAtP_of_hypotheses t iwahoriDegreeShifting_holds (SemistableCompatibility.BlockY.atPWS_of_tupleTensorBasePointSingle fun p _ _ _ => PeriodModule.tuple_base_point_holds p) galoisRepExistsConjUnramified_holds DeRhamReciprocity.iwPot (ChangeOfWeight.nonPolarized_baseChange_of_galoisReps galM_false) DeRhamReciprocity.frattini_avoidFieldKeepsJointImage_holds DeRhamReciprocity.avoidFieldsAndWitnesses_holds
theorem pa1 (t : ChangeOfWeight.T.LiftingWithWeightChange) : W0.PotentialAutomorphyAll .pcr :=
  DeRhamReciprocity.N.potential_automorphy_potCrystalline_of_inputs galM_false (liftingChangeOfWeightPure_of_changeOfWeight t) (ReciprocityAssembly₂.fontaine_mazur_irrInf_pol_of_potential_automorphy pa0) FramedDeformation.pZero (NonPolarizableAndCovers.geoPol2 pa0) DeRhamReciprocity.F.yStepZ_holds SemistableCompatibility.Main0.locS SemistableCompatibility.Main2.matX
    (SemistableCompatibility.I.ellipticBlockGeneral_of_galM galM_false)
theorem automorphyPotCrystalline_and_pure_of_changeOfWeight (t : ChangeOfWeight.T.LiftingWithWeightChange) : FontaineMazurIrreducible .pcr ∧ AutomorphyPotCrystalline ∧ PureHodgeTateWeights .pcr :=
  ⟨ReciprocityAssembly₂.l4 galoisRepExistsAlmostEverywhere_holds (pa1 t), ReciprocityAssembly₂.automorphyPotCrystalline_of galoisRepExistsAlmostEverywhere_holds (pa1 t), ReciprocityAssembly₂.purity (ReciprocityAssembly₂.l4 galoisRepExistsAlmostEverywhere_holds (pa1 t))⟩
theorem bijCr (t : ChangeOfWeight.T.LiftingWithWeightChange) : PotCrystallineBijection := ReciprocityAssembly₂.bijCr galoisRepExistsAlmostEverywhere_holds (pa1 t) (NonPolarizableAndCovers.geometric_of_potentialAutomorphy pa0 (dsB True) galoisRepExistsAlmostEverywhere_holds (pa1 t))
theorem potentialAutomorphy_deRham_of_weightChange (t : ChangeOfWeight.T.LiftingWithWeightChange) : W0.PotentialAutomorphyAll .dR :=
  DeRhamReciprocity.DeRhamPotentialAutomorphy.pa1 (DeRhamReciprocity.N.inN galM_false (liftingChangeOfWeightPure_of_changeOfWeight t) (ReciprocityAssembly₂.fontaine_mazur_irrInf_pol_of_potential_automorphy pa0) FramedDeformation.pZero (NonPolarizableAndCovers.geoPol2 pa0) DeRhamReciprocity.F.yStepZ_holds SemistableCompatibility.Main0.locS SemistableCompatibility.Main2.matX
      (SemistableCompatibility.I.ellipticBlockGeneral_of_galM galM_false)) SemistableCompatibility.Main0.locS SemistableCompatibility.Main2.matX
    SemistableCompatibility.FMain2.sepL0 SemistableCompatibility.End.stF SemistableCompatibility.I.blkSOf_holds (liftingWithMonodromyAtP_of_changeOfWeight t) (SemistableCompatibility.SenCharacterInfiniteImage.chInf' fun p _ => PadicHodge.local_admissibility_laws p)
    (SemistableCompatibility.coReg2_of SemistableCompatibility.regM2_holds) (AutomorphyLifting.T.bfF DeRhamReciprocity.kFl)
theorem top (t : ChangeOfWeight.T.LiftingWithWeightChange) :
    ReciprocityBijection .pst ∧ ReciprocityBijection .dR ∧ RegularGlobalReciprocity .pst ∧ RegularGlobalReciprocity .dR ∧ GaloisRepresentationIrreducible ∧ GaloisRepresentationGeometric .pst ∧ GaloisRepresentationGeometric .dR ∧ PureHodgeTateWeights .dR := topR (potentialAutomorphy_deRham_of_weightChange t)
theorem l4d (t : ChangeOfWeight.T.LiftingWithWeightChange) : FontaineMazurIrreducible .dR ∧ FontaineMazurIrreducible .pst := ⟨ReciprocityAssembly₂.l4 galoisRepExistsAlmostEverywhere_holds (potentialAutomorphy_deRham_of_weightChange t), ReciprocityAssembly₂.l4 galoisRepExistsAlmostEverywhere_holds (World.potentialAutomorphyAvoiding_pst (potentialAutomorphy_deRham_of_weightChange t))⟩
theorem odd (t : ChangeOfWeight.T.LiftingWithWeightChange) : OddSign .dR ∧ OddTwo .dR := ⟨(ReciprocityAssembly₂.odd (top t).2.2.2.2.1 (l4d t).1).1, (ReciprocityAssembly₂.odd (top t).2.2.2.2.1 (l4d t).1).2.1⟩
end ReciprocityAssembly
