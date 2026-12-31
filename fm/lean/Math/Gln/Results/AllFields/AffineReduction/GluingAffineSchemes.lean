import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.AllFields.AffineReduction.ClosedSubschemes

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits AffineSpace EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

theorem affGeom : St_AffGeom := by
  intro κ _ X M₁ M₂ f _ _ m₁ m₂ _ _ hf
  obtain ⟨h₁, h₂, -⟩ := hf
  obtain ⟨M, m, n₁, n₂, a₁, a₂, b₁, b₂, hM, hm, c₁, c₂, hu, e₁, e₂, P, P'⟩ := AffGeom.glue f m₁ m₂
  exact ⟨M, m, hM, hm, _, _, _, a₁, a₂, _, _, n₁, n₂, coord M₁, coord M₂, b₁, b₂, c₁, c₂, hu,
    fun _ g s => AffGeom.univ (Equiv.refl _) g s, fun _ g s => AffGeom.univ (Equiv.refl _) g s, e₁, e₂, P, P'⟩

end MainClauses.ArithmeticGeometry.Mixed
