import Mathlib
import Gln.ZilberPink.ModularCurves.GaloisOrbits.LegendreParameter
import Gln.ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G

theorem legendreNoCM_holds : ZilberPinkModularCurves.G.LegendreNoCM :=
  ZilberPinkModularCurves.G.legendreNoCM_of_G1b ZilberPinkModularCurves.G.modularRelTransport_holds

end ZilberPinkModularCurves.G
