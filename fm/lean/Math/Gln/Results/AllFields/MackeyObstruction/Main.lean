import Gln.Results.AllFields.Descent.Main
import Gln.Results.AllFields.Covers.Main
import Gln.Results.AllFields.MackeyObstruction.ParameterExtension
import Gln.Results.AllFields.MackeyObstruction.BaseChangeInductionLaws
import Gln.Results.AllFields.MackeyObstruction.SchurProjectiveRepresentations
import Gln.Results.AllFields.MackeyObstruction.GaloisTransgression
import Gln.Results.AllFields.MackeyObstruction.TransgressionSurjective
import Gln.Results.AllFields.MackeyObstruction.DescentOfSums
import Gln.Results.AllFields.MackeyObstruction.CliffordCorrespondence
import Gln.Results.AllFields.MackeyObstruction.Obstruction
import Gln.Results.AllFields.MackeyObstruction.CuspidalityCriterion

set_option autoImplicit false

open MainClauses.ArithmeticGeometry in
theorem SectionsAndComplements.Close.Gu.result : SectionsAndComplements.Close.Gu.Descents ∧ SectionsAndComplements.Close.Gu.Products :=
  ⟨glue DescentOverNumberFields.result twistedDescent.2.2.1 (extension AllSums.groups transfers_holds.2.2.1) st_field st_extension st_schur st_group st_onto st_clifford st_onSums st_obstruction, products⟩
