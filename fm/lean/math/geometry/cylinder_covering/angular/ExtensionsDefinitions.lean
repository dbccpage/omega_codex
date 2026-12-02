import geometry.cylinder_covering.angular.GeneralDefinitions
import geometry.cylinder_covering.angular.OrdinaryCapsDefinitions
import geometry.cylinder_covering.convexity.SquaredCapCoverDefinitions
import geometry.cylinder_covering.cartesian.CoverDefinitions
import geometry.cylinder_covering.angular.TableCoverDefinitions

namespace OAI

namespace CylinderCovering.AngularExtensions

def CoreStatement : Prop :=
  AngularGeneral.Statement ∧
  AngularOrdinaryCaps.OrdinaryCoverStatement ∧
  AngularCaps.SquaredCoverStatement ∧
  CartesianCoverStatement

def Statement : Prop := CoreStatement ∧ AngularTableCover.Statement

end CylinderCovering.AngularExtensions

end OAI
