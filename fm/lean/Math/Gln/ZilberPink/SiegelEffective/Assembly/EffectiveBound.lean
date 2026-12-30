import Gln.ZilberPink.SiegelEffective.EffectiveBound
import Gln.ZilberPink.SiegelEffective.ClassicalForms.Main
import Gln.ZilberPink.SiegelEffective.AtypicalForm.AtypicalSubvarieties

set_option autoImplicit false
namespace SiegelEffective.EffectiveBoundCorollaries
open SiegelZilberPink SiegelZilberPinkAssembly

theorem effective : SiegelEffective.Effective := SiegelEffective.effective
theorem effectiveAt : X.EffectiveAt := X.effectiveAt_of zilberPink SiegelEffective.effective
theorem effectiveY : Y.Effective := Y.effective good_holds SiegelEffective.effective
theorem galois : Y.Galois :=
  Y.galois_of fx J.mem_iff_quarterCondition good_holds effectiveProjectorSizeBound_holds (MumfordTateComplexityBound.effectiveEstimate_of J.frame3 lemNn) (rest.eqn (thetaRelationsFinitelyGenerated_of_open ⟨⟩) rest.cut) J.htn
    (MumfordTateComplexityBound.effective_complexity_bound_of_frame J.frame3)

end SiegelEffective.EffectiveBoundCorollaries
