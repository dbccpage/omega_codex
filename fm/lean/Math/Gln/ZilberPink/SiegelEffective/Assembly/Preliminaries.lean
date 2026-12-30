import Gln.ZilberPink.Siegel.Assembly.Main
import Gln.ZilberPink.Siegel.ThetaHeightExplicit.Main
import Gln.ZilberPink.ModularEffective.Assembly.Main
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Main
import Gln.ZilberPink.SiegelEffective.ThetaConstantsClass.Main
import Gln.ZilberPink.SiegelEffective.EffectiveSizes.Main
import Gln.ZilberPink.SiegelEffective.EffectiveComplexity.Main
import Gln.ZilberPink.SiegelEffective.EffectiveHeightGeometry.Main
import Gln.ZilberPink.SiegelEffective.ThetaDerivatives.Jets
import Gln.ZilberPink.SiegelEffective.ThetaDerivatives.Moments

set_option autoImplicit false
namespace SiegelEffective.J
open SiegelZilberPink SiegelZilberPinkAssembly

theorem frame3 : MumfordTateComplexityBound.Frame :=
  ⟨complex_structure_properties_of_open ⟨⟩, rational_symplectic_action_properties_of_open ⟨⟩, lieAlgebra_lemma_3 ⟨⟩, lieAlgebra_lemma_4 ⟨⟩, lieAlgebra_lemma_5 ⟨⟩, lieAlgebra_lemma_6 ⟨⟩, lieAlgebra_lemma_7 ⟨⟩, lieAlgebra_lemma_8 ⟨⟩, lieAlgebra_lemma_9 ⟨⟩, lieAlgebra_lemma_10 ⟨⟩,
    specialDomainsAdmissible_of_open ⟨⟩, transportOfStructure_of_open ⟨⟩, size_lemma_1 ⟨⟩, size_lemma_3 ⟨⟩, size_lemma_4 ⟨⟩, size_lemma_5 ⟨⟩, size_lemma_8 ⟨⟩, reducedIntegralTensorBound_of_open ⟨⟩, base_of_open ⟨⟩,
    red_of_open ⟨⟩, galoisMarkingExists_of_open ⟨⟩, galoisMarkingInverse_of_open ⟨⟩, galoisMarkingComposition_of_open ⟨⟩, conj_of_open ⟨⟩⟩

theorem pointCount_of_blocks : ModularEffective.EffectivePointCount :=
  have h := KhovanskiiBound.Final.leaves
  have l := ModularEffective.Final.leaves
  l.cnt h.alg (l.cst h.alg h.reg) (l.low h.alg
    (h.hyp h.alg (h.lowDimApproximation₂ h.alg (h.step h.alg h.exit h.lan)) h.det h.reg) (l.fork l.rel l.lift))

end SiegelEffective.J
