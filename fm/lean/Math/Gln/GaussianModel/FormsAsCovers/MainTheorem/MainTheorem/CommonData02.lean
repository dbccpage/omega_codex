import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.EnoughThetaFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.TowerLevels

namespace FormsAsCovers.Summit.Main
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Blur FormsAsCovers.Blur.True

variable (L : Lin) [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]

theorem exists_landsImpliesReady (two : 2 ≤ frank n) (m) : ∃ c : Summit.Robustness.Polytopes.Ready L n, (∀ s ∈ c.𝓖.sights, s.UsesOnly m) ∧
    ∀ ⦃T : Set (Grand.Test (Fin n) ℝ)⦄ ⦃A : Set (Laurent.Op (Sht (matrices L) n))⦄, T.Countable → A.Countable →
      ∃ r : Summit.Robustness.Polytopes.Ready L n, r.𝔾 = c.𝔾 ∧ r.𝓖 = c.𝓖 ∧ T ⊆ r.V ∧ A ⊆ r.A := by
  classical
  obtain ⟨𝔾, _, le, -, all⟩ := Summit.Robustness.Polytopes.exists_group (n := n) L (Set.empty_subset _) Set.countable_empty
  obtain ⟨⟨𝓗, -, ⟨H, μ, small, a, b⟩, uses⟩, S₀, low, h⟩ := And.intro (Total.exists_setting (L := L) two m (S := ∅) (by simp)) (Lower.exists_low (L := L) two m)
  obtain ⟨𝓖, e, k⟩ := h (Finset.subset_union_left (s₂ := 𝓗.sights)) (Set.countable_range fun p : ↥(S₀ ∪ 𝓗.sights) × 𝔾 => p.1.1.act ⟨p.2, special_le (le p.2.2)⟩)
  have sub : 𝓗.sights ⊆ 𝓖.sights := e ▸ Finset.subset_union_right
  replace all := all 𝓖 ⟨⟨H, μ, small, sub a, sub b⟩, fun g ψ => agrees_of_gap fun s m => (Sight.agrees_comp.1 (k _ ⟨(⟨s, e ▸ m⟩, g), rfl⟩ ψ) :)⟩
  obtain ⟨c, rfl, rfl, -⟩ := all Set.countable_empty Set.countable_empty
  refine ⟨c, e ▸ Finset.forall_mem_union.2 ⟨fun s i => ?_, uses⟩, all⟩
  obtain ⟨H, rfl | rfl⟩ := low s i
  exacts [.second H, .first H]

end FormsAsCovers.Summit.Main
