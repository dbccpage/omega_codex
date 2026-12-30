import Mathlib
import Gln.ZilberPink.Khovanskii.IndexedPointStatements
import Gln.ZilberPink.Khovanskii.Exit
import Gln.ZilberPink.Khovanskii.PfaffianCalculus.FunctionSpaces
import Gln.ZilberPink.Khovanskii.Rolle.Rolle
import Gln.ZilberPink.Khovanskii.Rolle.Iteration
import Gln.ZilberPink.Khovanskii.Count
import Gln.ZilberPink.Khovanskii.Step
import Gln.ZilberPink.Khovanskii.Hypersurfaces.Regular
import Gln.ZilberPink.Khovanskii.Hypersurfaces.Hypersurface
import Gln.ZilberPink.Khovanskii.Approximation.Part01
import Gln.ZilberPink.Khovanskii.Approximation.Approximation
import Gln.ZilberPink.Khovanskii.Bezout.Bezout
import Gln.ZilberPink.Khovanskii.Bezout.Determinant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace KhovanskiiBound.Final

theorem leaves : KhovanskiiBound.Leaves :=
  { alg := KhovanskiiBound.A.alg_holds
    exit := KhovanskiiBound.X.exit_holds
    bez := KhovanskiiBound.B.bezoutBound_holds
    auxiliaryAssignment := KhovanskiiBound.rolleStep_holds
    kh := KhovanskiiBound.khovanskiiBound_of_bezout_of_rolleStep
    lan := KhovanskiiBound.L.lan_holds
    step := KhovanskiiBound.step_holds
    lowDimApproximation₂ := KhovanskiiBound.L.lowDimApproximation_of_parameterReduction
    det := KhovanskiiBound.B.det_holds
    reg := KhovanskiiBound.H.reg_holds
    hyp := KhovanskiiBound.H.hyp_holds
    classCountBound_of_facts := KhovanskiiBound.classCountBound_of_facts_holds
    cnt := KhovanskiiBound.cnt_holds }

theorem khovanskii_bound_and_counts : KhovanskiiBound.KhovanskiiPfaffianBound ∧ KhovanskiiBound.PilaWilkieHabeggerPilaCount ∧ KhovanskiiBound.ClassCountBound := KhovanskiiBound.khovanskii_pilaWilkie_classCount_of_leaves leaves

end KhovanskiiBound.Final
