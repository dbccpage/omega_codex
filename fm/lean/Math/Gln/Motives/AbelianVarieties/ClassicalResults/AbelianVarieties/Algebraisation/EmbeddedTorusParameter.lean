import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.CanonicalThetaFrame

namespace AbelianMotives.ClassicalResults₂.SiegelFamily

theorem aFrame : StSeries → StBasis → StPeriod → ALefschetz → AFrame := fun hS hB hP hL g n m hn hm =>
  ClassicalToCanonicalTheta.exists_frame hS hB hP three_pos hm (hL g n m hn hm).1 (hL g n m hn hm).2

end AbelianMotives.ClassicalResults₂.SiegelFamily
