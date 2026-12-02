import geometry.cylinder_covering.radial.VariantsDefinitions
import geometry.cylinder_covering.radial.VariantsCore
import geometry.cylinder_covering.footprints.PhysicalConvergence
import geometry.cylinder_covering.physical.Finite
import geometry.cylinder_covering.barycentric.Finite
import geometry.cylinder_covering.caps.FiniteTheorem
import geometry.cylinder_covering.caps.FiniteShape
import geometry.cylinder_covering.caps.Geometry
import geometry.cylinder_covering.physical.Coverage
import geometry.cylinder_covering.footprints.QuadraticPhysicalFootprints
import geometry.cylinder_covering.footprints.Polygon

namespace OAI

namespace CylinderCovering

theorem radialVariants_proof : RadialVariantsStatement where
  core := radialVariantsCore
  physicalFootprintLimits := RadialFootprints.physical_footprint_area_limits
  physicalFinite := RadialPhysical.physical_finite
  barycentricFinite := RadialCoordinates.BarycentricFinite.finite_barycentric_sweeps
  halfheightFinite := HalfheightFinite.full_halfheight
  unitEdge := UnitEdgeFootprints.full_unit_edge

end CylinderCovering

end OAI
