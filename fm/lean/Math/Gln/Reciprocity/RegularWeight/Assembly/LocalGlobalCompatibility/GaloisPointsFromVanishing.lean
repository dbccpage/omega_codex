import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviProjection
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.LowAndHighDegrees
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.GaloisDoubledMultiset
import Gln.Reciprocity.RegularWeight.Assembly.Cohomology.ConditionalLifts
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.Purity
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.SiegelSatakeData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.NeatDeepLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentStrongApproximation
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace NeatLevelPullback
open AutomorphicCohomology.CongruenceLevelIdempotent WeightedShifting.CongruenceLevelNeat WeightedShifting.IntermediateLevelNeat
theorem geoG_holds (n : ℕ) : WeightedShifting.InteriorDegreeStatements.DeepLevelGeometricModel n := by
  intro F _ _ p _ S d k m m' Γ hn hk hd hS hov hm hΓ hΓ'
  obtain ⟨e, he, hidem, hcomm, -⟩ := IntegralDuality.partGL F n S
  have spm := spart (n := n) m (Ol p) he hidem hcomm
  have spM := spart (n := n) (m ⊔ m') (Ol p) he hidem hcomm
  have hΓe : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S m) := fun γ h => (spm.memG γ).1 (hΓ h)
  have hc : WeightedShifting.cong n S (m ⊔ m') ≤ WeightedShifting.cong n S m' := fun γ h => by
    simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap] at h ⊢
    exact fun w hw => principalCongruence_antitone₅ w ((le_sup_right : m' ≤ m ⊔ m') w) (h w hw)
  have hM : ∀ γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S (m ⊔ m')) → γ ∈ Γ := fun γ h => hΓ' (hc ((spM.memG γ).2 h))
  have sp := sPart_levK_of_prodGL (hΓ := hΓe) (M := m ⊔ m') spm hM
  have hN := neat_prodGL_congruenceLevel (n := n) IntegralDuality.congruenceTorsionFree_holds₂ (Fact.out : p.Prime) hov (fun w hw => (hS w (hov hw)).1)
    (fun w hw => le_trans (Nat.le_mul_of_pos_left _ hk) (hm w hw))
  have g0 := IntegralDuality.generalLinear_geometricData F n _ hn (levGL_levK_of_le (hΓ := hΓe) le_sup_left fun k hk => spM.eK k hk) (neat_levK_of_prodGL hN)
  have g1 := IntegralDuality.pullS (GLq F n) (GLa F n) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (IntegralDuality.RepresentationLines ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype))
    (rationalToAdelicGL₅ F n) _ _ Γ e (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep F (Fin n))).spanDownwardFamily (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
    _ id sp Function.bijective_id (fun _ _ => rfl) (fun A => by erw [Set.image_id]; exact Iff.rfl) g0
  rw [← hd, mul_comm]
  exact g1
end NeatLevelPullback
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem siegelLevelDatum_main : SiegelDatumStatements.SiegelLevelDatum :=
  siegelLevelDatum_holds (sgY_holds (unipotentCoordinateHom_holds unipotentLatticeAdditiveMap_holds) unipotentFunctionalHitsOne_holds) denseJ_holds
theorem parKillG_main : ParKillG := parKillG_of_sat (satLg_holds locSatN_holds locIw_holds)
theorem intLoG_van (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : InteriorDegreeStatements.IntLoG :=
  InteriorLowDegree.intLoG_holds (fun [IwahoriModel.Rank] => AutomorphicCohomology.latticeCoefficientVanishingStatement_of hV IntegralDuality.finTop_holds IntegralDuality.finPres_holds) siegelLevelDatum_main hsG_holds padA_holds
theorem interiorTorsionGalois_van (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : ∀ n, 0 < n → InteriorTorsionGalois n :=
  interiorTorsionGalois_holds IntegralDuality.finTop_holds (fun n _ => NeatLevelPullback.geoG_holds n)
    (fun n hn => intLoOf_holds (intLoG_van hV) (satUg_holds satakeSiegelGenerator_holds)
      (fun [IwahoriModel.Rank] => (AutomorphicCohomology.lifts_of hV IntegralDuality.finTop_holds IntegralDuality.finPres_holds IntegralDuality.baseCh_holds UnitaryTraceFormula.Top.galW).2.2.1)
      actExU_holds siegelProjectionExists_holds deepAtPLevelNeat_holds interiorAnnihilationCongruence_holds₂ n hn (ExponentZeroProof.kZero_holds n))
theorem twK_main : TwK := twK_holds (NormCharacterExistence.nuEx_holds NormCongruenceProof.normCg_holds)
theorem tGn_van (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : ∀ n, 0 < n → TGn n :=
  torsionGaloisInduction_holds (interiorTorsionGalois_van hV) flagStd_holds parKillG_main IntegralDuality.bdK nilI_holds (famProd_holds PointSum₂.ptSum_holds) twK_main
    actG_holds
theorem exists_galoisRep_cuspForm_of_vanishing (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : GaloisOfCuspForm :=
  galoisOfCuspForm_of_interiorTorsionGalois (interiorTorsionGalois_van hV) parKillG_main IntegralDuality.bdK nilI_holds
    (AutomorphicCohomology.eigPi_of IntegralDuality.baseCh_holds IntegralDuality.finTop_holds IntegralDuality.locP_holds) AutomorphicCohomology.pureSat_holds
end WeightedShifting
end
