import Gln.GaussianModel.SteinbergRankThree.Frames.HaarMeasure
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.ThinProfiles
noncomputable section
namespace SteinbergRankThree
open Maass Filter Topology

variable [Datum] {N : ℕ}

def G.toLevel (N : ℕ) (n : N ≠ 0) : Level 𝔾 where
  toSubgroup := (G.level N).map G.toGt
  compact := G.isCompact_level.image G.isOpenEmbedding_toGt.continuous
  normal := by
    rw [← map_one G.toGt, ← G.isOpenEmbedding_toGt.map_nhds_eq]
    refine eventually_map.2 ((G.eventually_level n).mono ?_)
    rintro g k _ ⟨u, m, rfl⟩
    have c := mul_mem (mul_mem k m) (inv_mem k)
    have e := G.conj_real ((G.real (G.realPart g))⁻¹ * g * u * ((G.real (G.realPart g))⁻¹ * g)⁻¹) (G.realPart g)
    rw [G.realPart_of_level c, one_mul, inv_one, mul_one, mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq] at e
    exact ⟨_, c, by rw [e]; simp [mul_assoc]⟩

theorem G.mem_toLevel {n : N ≠ 0} {u : 𝔾} : u ∈ G.toLevel N n ↔ ∃ g ∈ G.level N, G.toGt g = u := .rfl

theorem G.exists_toLevel {V : Set 𝔾} (h : V ∈ 𝓝 1) : ∃ (N : ℕ) (n : N ≠ 0), V ∈ 𝓝ˢ (SetLike.coe (A := Level 𝔾) (G.toLevel N n)) :=
  let ⟨N, n, l⟩ := G.exists_level_subset (G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) (interior_mem_nhds.2 h))
  ⟨N, n, subset_interior_iff_mem_nhdsSet.1 (Set.image_subset_iff.2 l)⟩

theorem G.frequently_fixes : ∃ᶠ α in thin 𝔾, ∃ N n, (G.toLevel N n).Fixes α := fun h => by
  obtain ⟨V, m, δ, d, h⟩ := Level.eventually_thin.1 (Level.thin_bot (G := 𝔾) ▸ h)
  obtain ⟨N, n, m⟩ := G.exists_toLevel (nhds_le_nhdsSet (one_mem _) m)
  refine (G.toLevel N n).thin_neBot.ne (eventually_false_iff_eq_bot.1 (Level.eventually_thin.2 ⟨V, m, δ, d, fun α z f s p => ?_⟩))
  exact h α z Level.bot_fixes s p ⟨N, n, f⟩

end SteinbergRankThree
