import Mathlib
import Gln.ZilberPink.ModularCurves.AxSchanuel.CuspArcs
import Gln.ZilberPink.ModularCurves.JInvariant.Surjectivity
import Gln.ZilberPink.ModularCurves.LocalBranches.Main
import Gln.ZilberPink.ModularCurves.AxSchanuel.GoodArcs
import Gln.ZilberPink.ModularCurves.AxSchanuel.DensityMain

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

theorem cuspArcs_holds : ZilberPinkModularCurves.I.I3d :=
  ZilberPinkModularCurves.I.cuspArcs_of_density ZilberPinkModularCurves.J.J1_holds ZilberPinkModularCurves.P.P4b_holds ZilberPinkModularCurves.I.I1c_holds ZilberPinkModularCurves.I.I2_holds

end ZilberPinkModularCurves.I
