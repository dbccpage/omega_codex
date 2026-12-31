import Gln.PCurvature.GrothendieckKatz.Top
import Gln.PCurvature.Main

namespace GrothendieckKatz

theorem grothendieck : GrothendieckConjecture := grothendieck_of_line PCurvatureTheory.grothendieck

theorem katz : KatzConjecture := katz_of_line PCurvatureTheory.grothendieck

theorem onLine : GrothendieckOnLine := onLine_of_line PCurvatureTheory.grothendieck

theorem functionField : FunctionField := functionField_of_line PCurvatureTheory.grothendieck

theorem inCoordinates : InCoordinates := inCoordinates_of_line PCurvatureTheory.grothendieck

end GrothendieckKatz
