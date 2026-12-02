import geometry.cylinder_covering.radial.VariantsCoreDefinitions
import geometry.cylinder_covering.footprints.PhysicalConvergenceDefinitions
import geometry.cylinder_covering.physical.FiniteDefinitions
import geometry.cylinder_covering.barycentric.FiniteDefinitions
import geometry.cylinder_covering.caps.FiniteDefinitions
import geometry.cylinder_covering.physical.PairedDefinitions

namespace OAI

namespace CylinderCovering
structure RadialVariantsStatement : Prop where
  core : RadialVariantsCoreStatement
  physicalFootprintLimits : RadialFootprints.PhysicalFootprintConvergenceStatement
  physicalFinite : RadialPhysical.PhysicalFiniteStatement
  barycentricFinite : RadialCoordinates.BarycentricFinite.Statement
  halfheightFinite : HalfheightFinite.Statement
  unitEdge : UnitEdgeFootprints.FullStatement
end CylinderCovering

end OAI
