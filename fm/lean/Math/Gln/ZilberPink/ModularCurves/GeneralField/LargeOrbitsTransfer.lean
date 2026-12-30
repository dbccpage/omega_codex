import Mathlib
import Gln.ZilberPink.ModularCurves.GeneralField.LargeOrbitsConditional
import Gln.ZilberPink.ModularCurves.GeneralField.FinitenessAlgebraicity
import Gln.ZilberPink.ModularCurves.GeneralField.DescentMain
import Gln.ZilberPink.ModularCurves.GeneralField.Specialisation
import Gln.ZilberPink.ModularCurves.GeneralField.EmbeddingExtension
import Gln.ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas
import Gln.ZilberPink.ModularCurves.GeneralField.Algebraicity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

theorem largeOrbitOverField_of_largeGaloisOrbits (hLO : ZilberPinkModularCurves.LargeGaloisOrbits) : LargeOrbitOverField :=
  largeOrbitOverField_of_given (Bm_of_largeOrbit hLO) C3_holds C4_holds G0_holds ZilberPinkModularCurves.G.modularRelTransport_holds ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds hLO
    modularRelSelfAlgebraic_holds

end ZilberPinkModularCurves.C
