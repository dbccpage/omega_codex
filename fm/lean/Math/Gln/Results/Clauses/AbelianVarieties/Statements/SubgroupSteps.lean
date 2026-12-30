import Gln.Results.Clauses.AbelianVarieties.Statements.GeometricSteps
import Gln.Results.Clauses.AbelianVarieties.Statements.AdjointTrace

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian

def St_subgroup_law : Prop := ∀ (K : Type) [Field K] (A : AbelianVariety K), (∀ (G : Scheme.{0}) (κ : G ⟶ A.X.left), IsSubgroupScheme A κ → ∃ M : RelativeGroupLaw K (κ ≫ A.X.hom), Additive' M (law A.X) ⟨κ, rfl⟩) ∧
  ∀ (B : AbelianVariety K) (φ : A.X ⟶ B.X), IsMonHom φ → IsSubgroupScheme A (pullback.fst φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left)
def St_tensor_pow : Prop := ∀ (X : Scheme.{0}) (𝓛 : X.Modules), (∀ a b : ℕ, Nonempty (𝓛.tensorPow (a + b) ≅ 𝓛.tensorPow a ⊗ 𝓛.tensorPow b) ∧ Nonempty ((𝓛.tensorPow a).tensorPow b ≅ 𝓛.tensorPow (a * b))) ∧
  ∀ 𝓝 : X.Modules, Nonempty (𝓝 ≅ 𝓛) → Scheme.Modules.IsInvertible 𝓛 → Scheme.Modules.IsInvertible 𝓝

end MainClauses.AbelianCuspForms
