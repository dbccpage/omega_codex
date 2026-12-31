import Gln.ZilberPink.SiegelEffective.Assembly.EffectiveBound
import Gln.ZilberPink.SiegelEffective.AtypicalForm.OptimalEquations
import Gln.ZilberPink.SiegelEffective.UniformBounds.Main
import Gln.ZilberPink.SiegelEffective.UniformBounds.BlockDiagonal
import Gln.ZilberPink.SiegelEffective.UniformBounds.SpecialDimension
import Gln.ZilberPink.SiegelEffective.UniformBounds.SingleFactorSupport
import Gln.ZilberPink.SiegelEffective.UniformBounds.GenericTuples
import Gln.ZilberPink.SiegelEffective.UniformBounds.CuttingOut
import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowersKey
import Gln.ZilberPink.SiegelEffective.UniformBounds.MonomialGrowth
import Gln.ZilberPink.SiegelEffective.UniformBounds.Integrality
import Gln.ZilberPink.SiegelEffective.UniformBounds.CongruenceQuotient
import Gln.ZilberPink.SiegelEffective.UniformBounds.Parameters.Part02
import Gln.ZilberPink.SiegelEffective.UniformBounds.Descent
import Gln.ZilberPink.SiegelEffective.UniformBounds.ConeIdealTree
import Gln.ZilberPink.SiegelEffective.UniformBounds.ThetaLevelCount

set_option autoImplicit false
namespace SiegelEffective.EffectiveBoundCorollaries
open SiegelZilberPink SiegelZilberPinkAssembly

theorem effectiveCut : X.EffectiveCut := X.effectiveCut_of fx good_holds SiegelEffective.effective

theorem pkg : ThetaPackage :=
  have c := P.congruenceCharacterExpansion_of_gaussianMomentCalculus J.gaussianMomentCalculus_holds
  rest.pkg J.gaussianMomentCalculus_holds rest.es2 (rest.der J.gaussianMomentCalculus_holds c rest.es2 (P.thetaJetsOfInputs_holds J.gaussianMomentCalculus_holds c P.qrt rest.es2)) (rest.thetaQuotientAlgebraicityOfInputs₂ J.gaussianMomentCalculus_holds c rest.es2)

theorem effectiveU : EffectiveUniformOptimalBound :=
  have b := U.FibrePowerBlockStatement.blk (rational_symplectic_action_properties_of_open ⟨⟩)
  have g := U.GenericTupleIndependence.gen_of fx b
  have l := U.LevelChangeOfLocus.of fx (size_lemma_7 ⟨⟩) (siegelSpace_lemma_12 ⟨⟩) (siegelSpace_lemma_15 ⟨⟩) (norm_of_open ⟨⟩) U.LevelRatioIntegrality.holds
  U.top
    (U.KEY.key_of fx (weaklySpecialAlgebraicity_of_open ⟨⟩) b (U.FibrePowerLieAlgebraProjection.up_of (lieAlgebra_lemma_4 ⟨⟩) (lieAlgebra_lemma_7 ⟨⟩) (lieAlgebra_lemma_9 ⟨⟩) (specialDomainsAdmissible_of_open ⟨⟩) b)
      (U.SingleFactorSupport.low_of fx (lieAlgebra_lemma_4 ⟨⟩) (weaklySpecialAlgebraicity_of_open ⟨⟩) b) g
      (U.FibrePowerCutStatement.cut_of (commutativeAlgebra_lemma_1 ⟨⟩) (commutativeAlgebra_lemma_2 ⟨⟩) (commutativeAlgebra_lemma_4 ⟨⟩) (mod_of_open ⟨⟩)))
    l (U.GenericTupleParameters.par_of fx b g U.FibrePowerGrowthStatement.gr U.LevelRatioIntegrality.holds)
    (U.FibrePowerRelationDescent.of fx (size_lemma_7 ⟨⟩) (siegelSpace_lemma_12 ⟨⟩) (siegelSpace_lemma_15 ⟨⟩) (norm_of_open ⟨⟩) U.FibrePowerGrowthStatement.gr U.LevelRatioIntegrality.holds l) (U.ConeIdealTreeStatement.coneIdealTreeStatement_holds J.mem_iff_quarterCondition fx)
    (U.theta_level_count_of fx J.mem_iff_quarterCondition good_holds effectiveProjectorSizeBound_holds pkg thetaConstantsClass_holds rest.cnt (MumfordTateComplexityBound.effectiveEstimate_of J.frame3 lemNn)
      (rest.eqn (thetaRelationsFinitelyGenerated_of_open ⟨⟩) rest.cut) J.htn (MumfordTateComplexityBound.effective_complexity_bound_of_frame J.frame3))

end SiegelEffective.EffectiveBoundCorollaries
