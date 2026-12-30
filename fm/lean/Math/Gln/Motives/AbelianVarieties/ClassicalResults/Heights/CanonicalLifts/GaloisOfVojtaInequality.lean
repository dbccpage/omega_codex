import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.OfThetaConstants
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ThetaConstantHeight
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.IgusaTransformation
import Gln.ZilberPink.Siegel.GaloisAction.Main
import Gln.ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import Gln.ZilberPink.Siegel.WeaklySpecial.SymplecticAction
import Gln.ZilberPink.Siegel.ThetaHeightComparison.GoodLevel
import Gln.ZilberPink.Siegel.ThetaHeightComparison.Conjugate

namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight

theorem canonicalLifts_of_gauss (h : GaussLog) (W : VersalFamily.Witness 2 3) : CanonicalLifts W :=
  canonicalLifts_of_theta (sZ h) (mK (SiegelZilberPink.ThetaGaloisAction.galoisMarkingExists_of_thetaPointConjugation SiegelZilberPink.L1_holds SiegelZilberPink.L2_holds SiegelZilberPink.Bridge.base_holds SiegelZilberPink.Bridge.thetaPointConjugation_holds))
    (tR (SiegelZilberPink.ThetaGaloisAction.galoisMarkingComposition_of_lemmas SiegelZilberPink.L1_holds SiegelZilberPink.L2_holds)) W

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
