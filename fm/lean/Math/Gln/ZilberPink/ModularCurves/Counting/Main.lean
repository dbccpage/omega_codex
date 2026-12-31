import Mathlib
import Gln.ZilberPink.ModularCurves.Counting.Statements
import Gln.ZilberPink.ModularCurves.Counting.Curve
import Gln.ZilberPink.ModularCurves.Counting.Nondegeneracy
import Gln.ZilberPink.ModularCurves.Counting.CurveCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.E

theorem curvePointCount_holds : ZilberPinkModularCurves.CurvePointCount :=
  ZilberPinkModularCurves.E.count_of_E ZilberPinkModularCurves.E.E1_holds ZilberPinkModularCurves.E.E2_holds ZilberPinkModularCurves.E.CountCurve_holds

end ZilberPinkModularCurves.E
