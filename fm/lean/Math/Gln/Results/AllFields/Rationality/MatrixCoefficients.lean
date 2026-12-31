import Gln.Results.AllFields.Rationality.Steps
import Gln.Results.AllFields.Rationality.IsotypicProjectors

set_option autoImplicit false

namespace SectionsAndComplements.Close.RationalityOfParameters

theorem coefficient : St_coefficient := fun _ _ _ _ _ _ _ _ good => GhProjector.main (fun v => GhProjector.sphericalLine (good v)) good

end SectionsAndComplements.Close.RationalityOfParameters
