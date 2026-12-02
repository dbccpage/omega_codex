import geometry.cylinder_covering.singular.ParameterRange
import geometry.cylinder_covering.singular.EdgeOneNormalization
import geometry.cylinder_covering.singular.ExtensionsDefinitions
import geometry.cylinder_covering.singular.EdgeOneCost
import geometry.cylinder_covering.singular.EdgeOneResults

namespace OAI

namespace CylinderCovering

theorem singularExtensions_proof : SingularExtensionsStatement :=
  ⟨FlexibleSingular.orthogonal_statement,
    SingularEdgeOneCover.flexible_cover,
    SingularEdgeOneCover.exact_cover,
    SingularEdgeOneCover.alternative_cover,
    SingularEdgeOneCover.cost_statement,
    SingularEdgeOneCover.alternative_cost,
    SingularEdgeOne.dictionary,
    SingularEdgeOneCover.normalization,
    SingularParameterRange.statement⟩

end CylinderCovering

end OAI
