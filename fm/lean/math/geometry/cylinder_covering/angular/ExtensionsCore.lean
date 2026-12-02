import geometry.cylinder_covering.angular.ExtensionsDefinitions
import geometry.cylinder_covering.angular.GeneralTheorem
import geometry.cylinder_covering.angular.OrdinaryCover
import geometry.cylinder_covering.convexity.SquaredCapCover
import geometry.cylinder_covering.cartesian.Cover

namespace OAI

namespace CylinderCovering.AngularExtensions

theorem core : CoreStatement :=
  ⟨AngularGeneral.general_cap, AngularOrdinaryCaps.ordinary_covers,
    AngularCaps.squared_cap_cover, CartesianCaps.cartesian_cover⟩

end CylinderCovering.AngularExtensions

end OAI
