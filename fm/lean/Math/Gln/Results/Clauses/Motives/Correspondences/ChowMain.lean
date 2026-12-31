import Gln.Results.Clauses.Motives.Chow.Assembly
import Gln.Results.Clauses.Motives.Correspondences.ChowUnconditionalSteps
import Gln.Results.Clauses.Motives.Correspondences.ChowLefschetzNumbers
import Gln.Results.Clauses.Motives.Projectors.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Chow

theorem Leaves.count : St_count :=
  st_count' st_cup st_sheets Leaves.natural Leaves.duality Leaves.generic Leaves.prime Leaves.core

theorem result : Result :=
  result_of Leaves.model Leaves.count Leaves.commute Projector.st_image ⟨pureMotives, poles_main, Collection.Top.reciprocity.1, isobaricReciprocity, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal,
    Collection.Top.langlandsGroup.2.2.rootNumber, artinConductor, pureWeilDeligne⟩ words st_sheets Leaves.hyper Leaves.prime Leaves.duality

end MainClauses.ArithmeticGeometry.Chow
