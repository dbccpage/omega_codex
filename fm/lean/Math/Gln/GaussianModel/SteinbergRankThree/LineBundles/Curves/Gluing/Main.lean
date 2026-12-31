import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Gluing.Rank

namespace SteinbergRankThree.Bundles.Curves
universe u
variable {M : Weights} {C : Coefficients}

def Factor.Pairs (F : Factor M C) (U : Set C.X) (f : M.nef → ℝ) (x : ℝ) : Prop := ∀ (v : C.T → ℝ) (θ : ℝ), 0 ≤ θ →
  (∀ y ∈ U, ∀ t, |C.coef y t - v t| ≤ θ) → |x - ∑ t, v t * central f F.base (F.curve t)| ≤ θ * ∑ t, central f F.base (F.curve t)

theorem Factor.exists_state (F : Factor M C) (R : Type u) [Ring R] [Length R] : ∃ ρ : State M R 2, ∀ P : NefGradedModule M R, P.Good →
    ∀ U j, MeasurableSet U → U ⊆ C.colour ⁻¹' {j} → P.Supported (F.bump U) → F.Pairs U P.hilbert (ρ.size P) := by
  refine ⟨⟨Gluing.toRank F R, Gluing.rank_kills, Gluing.rank_id_le F R⟩, fun P p U j u l s v θ _ h => ?_⟩
  have := Fact.mk p
  simpa only [Rank.size, Gluing.toRank, Gluing.rank_id, dotProduct, Gluing.vec_top j] using Gluing.deg_near u l s h

end SteinbergRankThree.Bundles.Curves
