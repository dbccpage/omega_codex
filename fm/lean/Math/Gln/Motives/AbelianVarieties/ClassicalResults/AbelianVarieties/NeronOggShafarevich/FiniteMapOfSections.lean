import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.FiniteMapLemmas

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂

theorem finite : LFinite := fun _ _ _ f _ _ _ 𝔓 _ h => Finite.isFinite_of_fibres f 𝔓 h

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
