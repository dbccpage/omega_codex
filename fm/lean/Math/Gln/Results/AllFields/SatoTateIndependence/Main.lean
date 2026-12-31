import Gln.Results.AllFields.SatoTateIndependence.EqualCharacters
import Gln.Results.AllFields.SatoTateIndependence.ImagesOverGalois
import Gln.Results.AllFields.SatoTateIndependence.RigidImages
import Gln.Results.AllFields.SatoTateIndependence.GroupsAgree
import Gln.Results.AllFields.SatoTateIndependence.PairOfSystems
import Gln.Results.AllFields.SatoTateIndependence.ClassFieldTheory
import Gln.Results.AllFields.SatoTateIndependence.Assembly

set_option autoImplicit false

namespace SectionsAndComplements.Close.Gr
open Two

theorem twoGroups (F : Type) [Field F] [NumberField F] : TwoGroups F :=
  twoGroups_of s_generic s_system langlands_group_with_class_field_theory (s_rigid (s_same s_alike) s_line) (s_agree s_generic s_system s_alike (s_same s_alike)) F

end SectionsAndComplements.Close.Gr
