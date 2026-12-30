import Gln.GaussianModel.Foundations.Lines.Frame

noncomputable section
namespace GaussianFoundations.Lines.Special

variable {N L F : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {A' : Line L r'}

def sections (k l : Fin 8) (a : F → A.Point) (b : F → A'.Point) (d w τ : ℝ) (c : F → ℝ) : L :=
  (A.tripod k).deg d ⊓ (A'.tripod l).deg w ⊓ ⨅ α, total ((a α).step k) (fun v => (b α).step l (v / τ)) (c α)

def defect [Fintype F] (d w τ : ℝ) (c : F → ℝ) : ℝ := ∑ α, (c α - τ * w / 2) - d

structure IsSpecial [Fintype F] (k l : Fin 8) (a : F → A.Point) (b : F → A'.Point) (d w τ : ℝ) (c : F → ℝ) : Prop where
  weight_pos : 0 < τ
  order_nonneg (α) : 0 ≤ c α
  defect_pos : 0 < defect d w τ c
  ne_bot : sections k l a b d w τ c ≠ ⊥

variable {k l : Fin 8} {a : F → A.Point} {b : F → A'.Point} {d w τ : ℝ} {c : F → ℝ} {Y : L}

theorem le_sections : Y ≤ sections k l a b d w τ c ↔ Y ≤ (A.tripod k).deg d ∧ Y ≤ (A'.tripod l).deg w ∧
    ∀ α, Y ≤ total ((a α).step k) (fun v => (b α).step l (v / τ)) (c α) := by
  simp [sections, and_assoc]

theorem le_sections_one : Y ≤ sections k l a b d w 1 c ↔ Y ≤ (A.tripod k).deg d ∧ Y ≤ (A'.tripod l).deg w ∧
    ∀ α, Y ≤ total ((a α).step k) ((b α).step l) (c α) := by
  simp [le_sections]

theorem defect_eq [Fintype F] : defect d w τ c = ∑ α, c α - Fintype.card F * (τ * w / 2) - d := by
  simp [defect]

end GaussianFoundations.Lines.Special
