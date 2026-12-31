import Gln.GaussianModel.Varieties.Descent.Main
import Gln.GaussianModel.Varieties.Product.Tensor

namespace GaussianVarieties.Weil
open GaussianCohomology Filter Topology GaussianFoundations.Laurent RamanujanBound GaussianVarieties.Statement

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin F)] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) [AlgClosed F] [γ.HasModels]

theorem span_bundles (X : Factor) : letI Y := X.blocks.var Qbar
    Submodule.span ℝ {γ.cl Y B.problem | (B : Cycle γ X) (_ : AtPoints B.problem) (_ : ∀ W : Cycle γ X, (∀ b ∈ B.problem, ∀ w ∈ W.problem, b.2 ⫫ w.2) →
      γ.IsCycle (tensor B.problem W.problem) ∧ γ.cl Y (tensor B.problem W.problem) = γ.cl Y B.problem * γ.cl Y W.problem)} = ⊤ := by
  refine top_unique ((γ.rational_eq_top _).ge.trans ((Product.span_smoothOn X.blocks γ _).ge.trans (Submodule.span_mono ?_)))
  rintro _ ⟨B, h, rfl⟩
  obtain ⟨C, a, e, m⟩ := Product.SmoothOn.exists_bundle h (X.blocks.var Qbar)
  exact ⟨C, a, e ▸ m, e⟩

end GaussianVarieties.Weil
