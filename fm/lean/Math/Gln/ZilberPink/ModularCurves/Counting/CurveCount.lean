import Mathlib
import Gln.ZilberPink.ModularCurves.Counting.CurveCountConditional
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas
import Gln.ZilberPink.ModularCurves.LocalBranches.Main
import Gln.ZilberPink.ModularCurves.LocalCount.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.E

theorem CountCurve_holds : ZilberPinkModularCurves.E.CountCurve :=
  ZilberPinkModularCurves.E.curveCountOfPieces_holds ZilberPinkModularCurves.P.P5_holds ZilberPinkModularCurves.J.J5b_holds ZilberPinkModularCurves.J.J5c_holds ZilberPinkModularCurves.J.J5d_holds ZilberPinkModularCurves.H.H8_holds

end ZilberPinkModularCurves.E
