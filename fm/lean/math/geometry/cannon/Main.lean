import Mathlib
import geometry.cannon.plane_topology.HomeoPlane
import geometry.cannon.boundary.BoundaryUniformComplementGraph
import geometry.cannon.boundary.BoundaryUniformConnectedComplement
import geometry.cannon.plane_topology.ChartTameFaceCount
import geometry.cannon.plane_topology.BoundaryBallCover
import geometry.cannon.plane_topology.InteriorRadiusControl
import geometry.cannon.boundary.BoundaryUniformRingPacking
import geometry.cannon.uniformization.BoundaryUniformizationInputs
import geometry.cannon.conformal.QuasiMobius
import geometry.cannon.conformal.PlaneWeakQSBounded
import geometry.cannon.actions.BoundaryAction

namespace OAI

/-! A group with a hyperbolic Cayley graph and spherical boundary admits a proper, cocompact action on hyperbolic three-space with finite kernel. -/

section
noncomputable section
namespace CannonRelease
universe u

theorem cannon (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (D : CayleyData G) (hthin : D.ThinTriangles)
    (hsphere : Nonempty (Boundary D ≃ₜ SphereTwo)) :
    ∃ ρ : G →* H3Isom, ProperAction ρ ∧ CocompactAction ρ ∧
      (ρ.ker : Set G).Finite := by
  obtain ⟨δ,hδ⟩ := hthin
  obtain ⟨φ⟩ := hsphere
  let _ := visualMetricSpace D hδ
  obtain ⟨ψ,hψ⟩ := boundary_quasiMobius_uniformizer D hδ φ
  exact boundary_uniformized_action D hδ ψ hψ
end CannonRelease

end
end

end OAI
