import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.VojtaGaussMap
import Gln.AbelianVarieties.ThetaHeight.GaussMapHeight

namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight

theorem gaussLog : GaussLog := gaussLog_of ThetaHeightTheory.gaussAll

theorem canonicalLifts (W : VersalFamily.Witness 2 3) : CanonicalLifts W := canonicalLifts_of_gauss gaussLog W

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
