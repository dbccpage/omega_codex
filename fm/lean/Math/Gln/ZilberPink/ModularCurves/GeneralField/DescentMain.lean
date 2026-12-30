import Mathlib
import Gln.ZilberPink.ModularCurves.GeneralField.Descent
import Gln.ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import Gln.ZilberPink.ModularCurves.GeneralField.EmbeddingExtension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

theorem C3_holds : ZilberPinkModularCurves.C.C3 :=
  ZilberPinkModularCurves.C.C3_of_G1b ZilberPinkModularCurves.G.modularRelTransport_holds ZilberPinkModularCurves.C.C1_holds

end ZilberPinkModularCurves.C
