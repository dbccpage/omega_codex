import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.MasserWustholz
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.FieldOfCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.SteinitzExtension
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.ThetaNullPointHouseShort
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Main

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.PeriodTheorem

theorem masserWustholz_of (t : HTorus) (h : HFamily) (W : VersalFamily.Witness 2 3) : MasserWustholz W :=
  masserOf t over_holds ext h SiegelFamily.frames_holds W fun g hg =>
    have B := VersalFamily.basic_holds 2 3 W g (by norm_num) (SiegelFamily.witness_smooth W (by norm_num) g)
    ⟨B, Curves.hasCurves_of_leaves (Curves.leaves 2 g) B (lMonodromy 2 _ _ (SiegelFamily.witness_level W hg)).1
      (lGalPairing 2 _ _ hg B (VersalFamily.pairing_holds 2 3 W)) (Cv.witness_hasCurves' W hg)⟩

end AbelianMotives.ClassicalResults₂.PeriodTheorem
