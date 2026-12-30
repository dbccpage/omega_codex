import Gln.Reciprocity.RegularWeight.NumberFields.Places.CMAndTotallyReal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.IsobaricMembers
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyReal
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.SelfDualUnitary
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.IntegralJInvariant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.NegativeDegreeTraces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SatakeParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AttachedRepresentations
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.CliffordTheory
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.CuspidalSupport
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.CMCompositum
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
section
open scoped Classical
noncomputable section
namespace RegularReciprocity
namespace ComplexConjugationOnCM

theorem zeroOf_of (ma : BaseChangeIsobaricSum₂) (g1 : AttachedConjugateForm) : RegularReciprocity.LocalGlobal₂.ZeroOf := fun l3 =>
  lgZero_of AutomorphyLifting.TrivialMonodromyCompatibility.localParameterFromTraces_holds AutomorphyLifting.TrivialMonodromyCompatibility.localParameterDimension_holds (trZ_of_negativeDegreeTraceWitness (keyZ_of l3 (unramifyingFieldExists_of_fldCM AutomorphyLifting.TrivialMonodromyCompatibility.existsCMFieldWithFrobenius_holds TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds AutomorphyLifting.TrivialMonodromyCompatibility.trivialMonodromyPotentiallyUnramified_holds) (tracesOfSemisimpleRep_of_baseChangeIsobaricSum ma (sphericalCompatibilityTwisted_of_conjugatePlace (sphericalAtConjugatePlace_of (galoisAttachedRepConjUnramified_of_conjugateForm g1)) AutomorphyLifting.TrivialMonodromyCompatibility.weilDeligneTraceCharacter_holds)) AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff))

end ComplexConjugationOnCM
end RegularReciprocity
end
end
section
end
section
open scoped Pointwise
namespace RegularReciprocity.SatakeBaseChange

theorem parI_baseChange_eq_resP {k K : DworkFamily.St.Fld} [NumberField k] [NumberField K] (h : k ≤ K) (A : AutomorphicTensorProduct.Isob k) (A' : AutomorphicTensorProduct.Isob K)
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (e : TotallyRealFunctoriality.IsWeilRestriction A A') (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal) :
    LocalLanglandsCorrespondence.parI (PolarisedDeformation.pt K P hP) A' = AutomorphicRepresentationsGL.resP (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) 1 (LocalLanglandsCorrespondence.parI (PolarisedDeformation.pt k P hP) A) := by
  have o : WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) 1 := ⟨h, one_mem _, (one_smul _ _).symm⟩
  have s1 : LocalLanglandsCorrespondence.SmP (LocalLanglandsCorrespondence.parI (PolarisedDeformation.pt K P hP) A') := SolubleTowers.CvP.smallParameter_of_unitary (LocalLanglandsCorrespondence.uniP_of_in CyclicBaseChange.T.op.core.gl) LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (PolarisedDeformation.pt K P hP) uA'
  have s2 : LocalLanglandsCorrespondence.SmP (LocalLanglandsCorrespondence.parI (PolarisedDeformation.pt k P hP) A) := SolubleTowers.CvP.smallParameter_of_unitary (LocalLanglandsCorrespondence.uniP_of_in CyclicBaseChange.T.op.core.gl) LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (PolarisedDeformation.pt k P hP) uA
  refine LocalLanglandsCorrespondence.exP _ _ _ s1 (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smooth_parameter_restrict s2) (((LocalLanglandsCorrespondence.recS LocalLanglandsCorrespondence.galA LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal _).2 _ _).1.1 ?_)
  rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over o]
  exact e P hP

theorem parRes : ParRes := fun _ _ _ _ h A A' uA uA' e P hP => parI_baseChange_eq_resP h A A' uA uA' e P hP

theorem bcSat : BaseChangeSatakeParameters₂ :=
  bcSat_of RegularReciprocity.basic RegularReciprocity.w0Laws RegularReciprocity.w0Calc CyclicBaseChange.T.op.op4.op3.X2' parRes (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)) (satakeBaseChangeRelation_of_twAbs RegularReciprocity.basic RegularAlgebraicPatching.twAbsL)

theorem galoisRep_regularAlgebraic_totallyRealOrCM : GalK :=
  galK_of_galoisRepExistsAlmostEverywhere RegularReciprocity.w0Skel.galoisRepOfForms_false_of_exists RegularReciprocity.CliffordConjugateSum.existsAlmostEverywhere_of_existsConjUnramified RegularReciprocity.w0Laws.bas DworkFamily.T.lat BaseChangeMemberGaloisRep.exUnit BaseChangeMemberGaloisRep.infTw BaseChangeMemberGaloisRep.unitaryTwistExponentHalfIntegral_holds RegularAlgebraicPatching.twAbsL

theorem baseChangeIsobaricSum_holds : ComplexConjugationOnCM.BaseChangeIsobaricSum₂ :=
  baseChangeIsobaricSum_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (baseChangeMembers_of AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps bcSat) galoisRep_regularAlgebraic_totallyRealOrCM sumRep

end RegularReciprocity.SatakeBaseChange

namespace RegularReciprocity.LocalGlobal₂
theorem zeroOf : ZeroOf := fun l3 =>
  ComplexConjugationOnCM.lgZero_of AutomorphyLifting.TrivialMonodromyCompatibility.localParameterFromTraces_holds AutomorphyLifting.TrivialMonodromyCompatibility.localParameterDimension_holds (ComplexConjugationOnCM.trZ_of_negativeDegreeTraceWitness (ComplexConjugationOnCM.keyZ_of l3
    (ComplexConjugationOnCM.unramifyingFieldExists_of_fldCM AutomorphyLifting.TrivialMonodromyCompatibility.existsCMFieldWithFrobenius_holds TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds AutomorphyLifting.TrivialMonodromyCompatibility.trivialMonodromyPotentiallyUnramified_holds)
    (ComplexConjugationOnCM.tracesOfSemisimpleRep_of_baseChangeIsobaricSum SatakeBaseChange.baseChangeIsobaricSum_holds (ComplexConjugationOnCM.sphericalCompatibilityTwisted_of_conjugatePlace (ComplexConjugationOnCM.sphericalAtConjugatePlace_of (SatakeBaseChange.galoisAttachedRepConjUnramified_of_parity BaseChangeMemberGaloisRep.attachedConjugateForm')) AutomorphyLifting.TrivialMonodromyCompatibility.weilDeligneTraceCharacter_holds))
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff))
end RegularReciprocity.LocalGlobal₂
end
section
namespace RegularReciprocity.RestrictedParameterSupport

theorem baseChangeIwahoriMembers_holds : BaseChangeIwahoriMembers :=
  bcAut_of (SatakeBaseChange.baseChangeMembers_of AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps SatakeBaseChange.bcSat) conjugationOnPlaceUnder_holds (iwahoriFixedOfUnramified_of LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal CyclicBaseChange.Top.inn.glob)
    (evFix_of NonPolarizableAndCovers.iwLoc) finSph (unrSphK_of (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal))
    (piUnr_of (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes') ovFin frobAE

end RegularReciprocity.RestrictedParameterSupport

namespace RegularReciprocity.LocalGlobal₂

theorem localGlobalSemisimpleOfIwahori_holds : LocalGlobalSemisimpleOfIwahori := fun h3 iw => by
  intro l m _ ι π r P hP hm hn hra a hl
  exact RegularReciprocity.RestrictedParameterSupport.of_neg ι (π.pt P hP) r (π.normalizedTwistParameter P hP) a.1.1 (AutomorphyLifting.TrivialMonodromyCompatibility.localParameterDimension_holds m π P hP hm)
    (RegularReciprocity.RestrictedParameterSupport.negDeg_of iw (RegularReciprocity.RestrictedParameterSupport.memNeg_of (RegularReciprocity.RestrictedParameterSupport.mem2Neg_of h3
      (RegularReciprocity.RestrictedParameterSupport.frobeniusCMFieldExists_of_auxiliaryField CyclicBaseChange.Top.inn.glob UnitaryTraceFormula.pLC (RegularReciprocity.RestrictedParameterSupport.auxiliaryFieldAtPrime_of_splitPrimes UnitaryTraceFormula.pLC (RegularReciprocity.RestrictedParameterSupport.auxiliaryFieldWithSplitPrimes_of_cases (RegularReciprocity.RestrictedParameterSupport.fldGc_of
        (fun _ _ _ _ _ _ le hP h hφ => TotallyRealAndCMFunctoriality.CharacterBounds.frob_up WeilDeligneTheory.weil le hP h hφ) AutomorphyLifting.TrivialMonodromyCompatibility.existsCMFieldWithFrobenius_holds UnitaryTraceFormula.qF UnitaryTraceFormula.pLC) (RegularReciprocity.RestrictedParameterSupport.fldGt_of
        (fun _ _ _ _ _ _ le hP h hφ => TotallyRealAndCMFunctoriality.CharacterBounds.frob_up WeilDeligneTheory.weil le hP h hφ) TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds UnitaryTraceFormula.qF UnitaryTraceFormula.pLC
        fun _ _ hF hE => AutomorphyLiftingStatement.isCMField_sup_of_totallyReal_imaginaryQuadratic hF hE))) AutomorphyLifting.TrivialMonodromyCompatibility.trivialMonodromyPotentiallyUnramified_holds
        (RegularReciprocity.RestrictedParameterSupport.unramifiedSupportConjugate_of WeilDeligneTheory.weil (RegularReciprocity.RestrictedParameterSupport.parSmul_of (LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
          fun _ π v z => AutomorphicRepresentationsGL.Lc.good_tw (x := WeilDeligneTheory.ptV π.k v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.π v) z) (RegularReciprocity.RestrictedParameterSupport.resComp_of WeilDeligneTheory.weil)))
      (RegularReciprocity.RestrictedParameterSupport.bcStep_of AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff RegularReciprocity.RestrictedParameterSupport.baseChangeIwahoriMembers_holds
        (RegularReciprocity.RestrictedParameterSupport.baseChangeGaloisDecomposition_of (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (RegularReciprocity.BaseChangeMemberGaloisRep.galMem h3))))
      (RegularReciprocity.RestrictedParameterSupport.iwahoriSphericalCharacter_of RegularReciprocity.IwahoriCuspidalSupport.supIw)) l m ι π r P hP hm hn hra a hl)

end RegularReciprocity.LocalGlobal₂

end
