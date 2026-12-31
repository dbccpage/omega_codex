import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.NormalisationFlatBaseChange

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂

theorem normal (h : LIntegral) : LNormal := by
  intro R K _ _ _ _ _ _ D P P₀ P' X π π₀ π' a b j _ _ _ ha hb
  exact Normal.isIso_of_integralClosure R K D.R' (h R K D) π π₀ π' a b j ha hb

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
