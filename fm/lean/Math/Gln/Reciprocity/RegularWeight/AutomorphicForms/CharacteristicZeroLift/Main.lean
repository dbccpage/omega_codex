import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.CohomologyComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.EigensystemUniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LevelComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.SphericalVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.IntegralEigenvalues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.CharacterDecomposition
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalScalarAction
variable [Rank]

theorem fixed {E : Fld} [NumberField E] [IsCMField E] {w : Pl E} {L : Level ℂ (UUa E)} {S : Finset (Pl E)}
    {j : GLv (Fin (2 * Rank.r)) w →* UUa E} {σ : Rp (GLv (Fin (2 * Rank.r)) w)} (hL : UnitaryProductLevel L S) (hw : w ∉ S)
    (hj : IsLocalUnitaryEmbedding w j) {y : σ.Y} (hy : IsoAt L j σ y) : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), σ.π u y = y := by
  intro u hu
  obtain ⟨J, -, hK, hJ⟩ := hL.prod
  obtain ⟨J', -, hJ', hχ⟩ := hL.ker
  have hc : cP w ∉ S := fun h => hw (by have := (hL.split _ h).2; rwa [UnitaryLift.conjPlace_conjPlace₆] at this)
  have h1 : j u ∈ L.K := by rw [hK]; exact SplitPairComponents.mem_loc hJ hj hw hc hu
  rw [hy u h1, hχ ⟨j u, h1⟩ (SplitPairComponents.mem_loc hJ' hj hw hc hu)]
  simp

theorem sphSc : CharZeroLiftStatements.SphSc := by
  intro E _ _ w n
  refine ⟨fun L S j σ hL hw hj hg hs hn => ⟨UnitaryTraceFormula.ev w (2 * Rank.r) n (AutomorphicTensorProduct.sat σ), fun y hy => ?_⟩,
    fun j => DoubleCosetOrbitIsotypic.dbl_map j _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _), fun p _ ι => ?_⟩
  · rw [DoubleCosetOrbitIsotypic.act_dbl σ _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)]
    exact UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul hg hs hn (fixed hL hw hj hy)
  · rw [TypeVectorHeckePoint.complexify_eq_mapRingHom, TypeVectorHeckePoint.map_dbl ι _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)]

end SphericalScalarAction
end AutomorphicCohomology
end
end
section
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]

theorem sphSc_holds : CharZeroLiftStatements.SphSc := SphericalScalarAction.sphSc

theorem small_holds : CharZeroLiftStatements.Small :=
  ⟨fun E _ _ S => ⟨AuxiliaryPrimeExistence₂.aux_ex S, AuxiliaryPrimeExistence₂.bad_ex S⟩, fun T _ R N ℓ t ht => ValuationDivisibilityGenericElement.gen_mem R N ℓ t ht,
    fun p _ c hc => ValuationDivisibilityGenericElement.dvd_pow p c hc⟩

end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem liftGOf_holds [IwahoriModel.Rank] : LiftGOf :=
  CharZeroLiftStatements.asm AbstractCohomologyComparison.bridgeOf unitaryBridgeImplication_holds HeckeSupportLevel.shrunkLevelAction_holds sphSc_holds small_holds FunctionComparison.final
end AutomorphicCohomology
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace TypeVectorSphericalPoint
variable [IwahoriModel.Rank]
theorem ldIso_holds : LiftingSubstatements.IsotypicEqSphericalOffS := TypeVectorsSpherical.ldIso
theorem galoisPointOfCuspForm_holds : LiftingSubstatements.GaloisPointOfCuspForm := TypeVectorHeckePoint.galoisPointOfCuspForm_of_charpolyIntegrality HeckeEigenvalueIntegrality.ldpInt
end TypeVectorSphericalPoint
end AutomorphicCohomology
end
end
section
noncomputable section
namespace AutomorphicCohomology
variable [IwahoriModel.Rank]
theorem liftCOf_holds : LiftCOf :=
  ComplexLiftAssembly.liftCOf_of GenericElementExistence₂.ldGen PadicCoefficientRing.coefficientsContinuousFreeFinite_holds characterDecompositionWeightZero_holds TypeVectorSphericalPoint.ldIso_holds TypeVectorSphericalPoint.galoisPointOfCuspForm_holds
end AutomorphicCohomology
end
end
