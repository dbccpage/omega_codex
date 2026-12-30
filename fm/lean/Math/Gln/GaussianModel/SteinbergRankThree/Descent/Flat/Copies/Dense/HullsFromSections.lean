import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.FunctionSections
import Gln.GaussianModel.MaassForms.RichFields.HallStatement

namespace SteinbergRankThree.Descent.Copy.Probe

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hall

variable {k Ω : Lin} [Tensor k] [Complete k] [Tensor Ω] [Complete Ω] {c : SitedFieldEmbedding k Ω} {O K Y : Ω.Sub Unit} {C : k.Sub Unit} {η Λ : ℝ} {P R : Set Site}
  (p : Probe c.range P η O K) (s : Sections η O K Y (c C)) (y : On Rᶜ Y) (sub : P ⊆ R) (l : 0 < Λ)
include p s y sub l

theorem le_surplus : exc ⊤ O / Λ * (1 - rawHull c.range Λ ⊤ Y - 3 * η * Λ) ≤ surplus R (1 - exc ⊤ O / Λ) C := by
  obtain ⟨M, m, o⟩ : ∃ M, IsMinimiser c.range Λ ⊤ Y M ∧ On Rᶜ M := ⟨_, isMinimiser (Class.top _) l.le Y, on_minimiser l.le (Class.top _) y⟩
  rw [← Set.compl_subset_compl] at sub
  have a := p.excess_sections_le₈ (c.range_self C) s (On.mono y sub) m.mem (On.mono o sub)
  obtain ⟨B, rfl⟩ := c.range_apply.1 m.mem
  have b := Hall.le_surplus (c.on_iff.1 o) (1 - exc ⊤ O / Λ) C
  have r : exc ⊤ (c B) = 1 - rk B := by simp [exc]
  rw [c.excess_hom_eq, excess_eq_rank_sub_rank_inf₂ B, inf_comm, ← div_mul_cancel₀ (exc ⊤ O) l.ne'] at a
  rw [m.eq, r]; linarith

theorem surplus_le (le : O ≤ c C) : surplus R (1 - exc ⊤ O / Λ) C ≤ exc ⊤ O / Λ * (1 - rawHull c.range Λ ⊤ Y + 2 * η * Λ) := by
  have o : On Rᶜ (crowd R (1 - exc ⊤ O / Λ) C) := crowd_off
  unfold surplus
  generalize crowd R _ C = B at o
  rw [← Set.compl_subset_compl] at sub
  have a := p.le_excess_sections₂ (c.range_self C) s (On.mono y sub) le (c.range_self B) (c.on (On.mono o sub))
  have r : exc ⊤ (c B) = 1 - rk B := by simp [exc]
  have := p.size_pos
  rw [c.excess_hom_eq, excess_eq_rank_sub_rank_inf₂ B, inf_comm, ← div_mul_cancel₀ (exc ⊤ O) l.ne'] at a
  grw [rawHull_le l.le (c.range_self B), r]; linarith

end SteinbergRankThree.Descent.Copy.Probe
