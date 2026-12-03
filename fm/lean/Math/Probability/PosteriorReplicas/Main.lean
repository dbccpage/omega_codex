import probability.posterior_replicas.information.HaarStateBound
import probability.posterior_replicas.information.HeadlineInformation
import probability.posterior_replicas.learners.HaarLawIdentification
import probability.posterior_replicas.learners.JointLawBridge

namespace OAI

namespace PosteriorReplicas
universe u

theorem main : EqualLabelMeasureIdentity ∧ EqualLabelVersions ∧
    GaussianReplicaBlock ∧ DistanceReplicaBlock ∧ HaarReplicaBlock ∧
    SyntheticReplicaBlock ∧ IncidenceReplicaBlock ∧
    PosteriorRegression.SubquadraticMemory.{u} :=
  ⟨equalLabelMeasureIdentity, equalLabelVersions, gaussianReplicaBlock,
    distanceReplicaBlock, haarReplicaBlock, syntheticReplicaBlock,
    incidenceReplicaBlock, PosteriorRegression.subquadratic_memory⟩

theorem source_main : EqualLabelMeasureIdentity ∧ EqualLabelVersions ∧
    GaussianReplicaBlock ∧ DistanceReplicaBlock ∧ HaarReplicaBlock ∧
    SyntheticReplicaBlock ∧ IncidenceReplicaBlock ∧
    PosteriorRegression.KernelSubquadraticMemory.{u} :=
  ⟨equalLabelMeasureIdentity, equalLabelVersions, gaussianReplicaBlock,
    distanceReplicaBlock, haarReplicaBlock, syntheticReplicaBlock,
    incidenceReplicaBlock, PosteriorRegression.kernel_subquadratic_memory⟩
end PosteriorReplicas

end OAI
