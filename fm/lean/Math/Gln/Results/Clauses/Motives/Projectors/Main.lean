import Gln.Results.Clauses.Motives.Projectors.Assembly
import Gln.Results.Clauses.Motives.Projectors.SpreadingFiniteness
import Gln.Results.Clauses.Motives.Projectors.SpreadingCorrespondence
import Gln.Results.Clauses.Motives.Projectors.LefschetzTraceFormula
import Gln.Results.Clauses.Motives.Projectors.WeightSeparation
import Gln.Results.Clauses.Motives.Projectors.EquivariantImage
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Main
import Gln.Results.Clauses.LFunctions.Poles.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Projector

theorem result : Result :=
  result_of st_finite st_model st_count st_separate st_image ⟨pureMotives, poles_main, Collection.Top.reciprocity.1, isobaricReciprocity, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal,
    Collection.Top.langlandsGroup.2.2.rootNumber, artinConductor, pureWeilDeligne⟩

end MainClauses.ArithmeticGeometry.Projector
