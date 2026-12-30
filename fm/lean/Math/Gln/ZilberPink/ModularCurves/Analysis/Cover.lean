import Mathlib
import Gln.ZilberPink.ModularCurves.Analysis.CompactCover
import Gln.ZilberPink.ModularCurves.Analysis.StripCover
import Gln.ZilberPink.ModularCurves.Analysis.SpanDomination
import Gln.ZilberPink.ModularCurves.Analysis.LocalCover
import Gln.ZilberPink.ModularCurves.Analysis.CuspDomination
import Gln.ZilberPink.ModularCurves.Analysis.CoverGrouping

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A

theorem discCover_holds : DiscCover := discCover_of_localCover taylorDominationCompact_holds localCover_holds Cov_mono_holds Cov_iUnion_holds

theorem halfStripCover_holds : HalfStripCover := halfStripCover_of_localCover localCover_holds taylorDominationHalfStrip_holds

theorem halfStripCoverStatement_holds : HalfStripCoverStatement := halfStripCover_holds

end ZilberPinkModularCurves.A
