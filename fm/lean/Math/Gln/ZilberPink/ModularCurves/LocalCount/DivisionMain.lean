import Mathlib
import Gln.ZilberPink.ModularCurves.LocalCount.Division
import Gln.ZilberPink.ModularCurves.LocalCount.OmegaInjective

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H

theorem H5_holds : ZilberPinkModularCurves.H.H5 :=
  ZilberPinkModularCurves.H.H5_of_OmegaInj ZilberPinkModularCurves.H.OmegaInj_holds

end ZilberPinkModularCurves.H
