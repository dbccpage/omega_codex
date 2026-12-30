import Gln.GaussianModel.Varieties.CycleClasses.CycleClass
noncomputable section
namespace GaussianVarieties.Germs
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound
variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {S : Blocks} (γ : Germs F R)
  (X : Variety Qbar) [Embedded X S]

def rational : Submodule ℝ (Λ X γ) := .span ℝ {x | ∃ (α : Type) (_ : Fintype α) (W : Problem S F α), W.Countable ∧ γ.IsCycle W ∧ γ.cl X W = x}

variable {γ} in
theorem IsCycle.mem_rational [Fintype α] {W : Problem S F α} (h : γ.IsCycle W) (c : W.Countable) : γ.cl X W ∈ γ.rational X :=
  Submodule.subset_span ⟨α, _, W, c, h, rfl⟩
end GaussianVarieties.Germs
