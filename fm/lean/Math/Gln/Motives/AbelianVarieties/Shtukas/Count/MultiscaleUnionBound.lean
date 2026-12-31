import Gln.Motives.AbelianVarieties.Shtukas.Count.Mean
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Count
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real
open scoped BigOperators

section
variable {N S : System} {α : Type} [Fintype α] {μ : α → ℝ} {Λ : ℝ → Rule N S α} {Ψ : Rule N S α}
  {Ω : Type} [Finite Ω] [Nonempty Ω]

def blend (Λ : ℝ → Rule N S α) {m : ℕ} (s : Fin (m + 1) → ℝ) : Rule N S α := fun Ω C => bar fun j => Λ (s j) Ω C

theorem IsFlow.blend (h : IsFlow μ Λ) (hS : S.Exact) {m : ℕ} {s : Fin (m + 1) → ℝ} (one : ∀ j, 1 ≤ s j) :
    IsMean μ (blend Λ s) := .bar hS fun j => h.mean (one_pos.trans_le (one j))

end

theorem level_mem {i q : ℕ} (h : i < q) : ((i + 1) / (q + 2) : ℝ) ∈ Set.Icc 0 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by have := Nat.cast_lt (α := ℝ).2 h; linarith) (by positivity)⟩

end ShtukaTheory.Count
