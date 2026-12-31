import Gln.PCurvature.GrothendieckKatz.Main
import Gln.PCurvature.GrothendieckKatz.Fields.Induction
import Gln.PCurvature.GrothendieckKatz.Fields.Forms
import Gln.PCurvature.GrothendieckKatz.Fields.AnyPoint
import Gln.PCurvature.GrothendieckKatz.Line.Specialization
import Gln.PCurvature.GrothendieckKatz.Line.Rationals

noncomputable section

open scoped Matrix

namespace GrothendieckKatz

theorem coordinateForm_of_line (h : PCurvatureTheory.Grothendieck) : CoordinateForm :=
  coordinateForm_of_seriesForm (seriesForm_rat h).of_rat

theorem grothendieck_of_line (h : PCurvatureTheory.Grothendieck) : GrothendieckConjecture :=
  (coordinateForm_of_line h).grothendieck

theorem katz_of_line (h : PCurvatureTheory.Grothendieck) : KatzConjecture := (coordinateForm_of_line h).katz

theorem onLine_of_line (h : PCurvatureTheory.Grothendieck) : GrothendieckOnLine :=
  (coordinateForm_of_line h).onLine

theorem functionField_of_line (h : PCurvatureTheory.Grothendieck) : FunctionField :=
  (coordinateForm_of_line h).functionField

theorem inCoordinates_of_line (h : PCurvatureTheory.Grothendieck) : InCoordinates :=
  (coordinateForm_of_line h).inCoordinates

end GrothendieckKatz
