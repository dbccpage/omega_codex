import Gln.ZilberPink.SiegelEffective.Assembly.Preliminaries
import Gln.ZilberPink.SiegelEffective.EffectiveHeightBound.Main
import Gln.ZilberPink.SiegelEffective.ThetaDerivatives.QuarticRelation
import Gln.ZilberPink.SiegelEffective.ThetaDerivatives.SublatticeSums
import Gln.ZilberPink.SiegelEffective.ThetaEquations.Statement

set_option autoImplicit false
namespace SiegelEffective.J
open SiegelZilberPink SiegelZilberPinkAssembly

theorem gaussianMomentCalculus_holds : P.GaussianMomentCalculus := P.M.gaussianMomentCalculus_of (axSchanuel_lemma_13 ⟨⟩)
theorem mem_iff_quarterCondition (g M : ℕ) (hM : 0 < M) (T : Finset (LevelCharacteristic g M)) : T ∈ QuarterTransversals g M ↔ SiegelHeightBound.Qtr T :=
  mem_quarterTransversals.trans (Bridge.isQT_iff_quarterTransversal hM T)
theorem htn : HTn := effectiveHeightBound_of part1n.2.2.2.2.2.1 MumfordTateComplexityBound.G5n_holds

structure Rest : Prop where
  top : EffectiveTheoremFromIntermediates
  good : EffectiveGoodLevel
  es2 : P.ThetaQuotientEstimate
  der : P.ThetaDerivativeOfInputs
  thetaQuotientAlgebraicityOfInputs₂ : P.ThetaQuotientAlgebraicityOfInputs
  pkg : P.ThetaPackageOfInputs
  cnt : PointCountBound
  lemN : LemNn
  cut : Q.SmallRelationsSuffice
  eqn : Q.ThetaEquationsOfInputs

theorem effective_of (o : Rest) : Effective :=
  have c := P.congruenceCharacterExpansion_of_gaussianMomentCalculus gaussianMomentCalculus_holds
  o.top o.good frame_holds effectiveProjectorSizeBound_holds
    (o.pkg gaussianMomentCalculus_holds o.es2 (o.der gaussianMomentCalculus_holds c o.es2 (P.thetaJetsOfInputs_holds gaussianMomentCalculus_holds c P.qrt o.es2)) (o.thetaQuotientAlgebraicityOfInputs₂ gaussianMomentCalculus_holds c o.es2)) thetaConstantsClass_holds o.cnt
    (MumfordTateComplexityBound.effectiveEstimate_of frame3 o.lemN) (o.eqn (thetaRelationsFinitelyGenerated_of_open ⟨⟩) o.cut) htn (MumfordTateComplexityBound.effective_complexity_bound_of_frame frame3)

end SiegelEffective.J
