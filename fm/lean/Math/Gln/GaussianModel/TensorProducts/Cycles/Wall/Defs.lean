import Gln.GaussianModel.TensorProducts.Cycles.LabelTest
import Gln.GaussianModel.TensorProducts.Windows.Main

noncomputable section
namespace GaussianTensorProducts.Theory
open Grand Grand.𝔸 Grand.Limit GaussianTensorProducts.Window

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R : ι → ℝ} (𝒯 : Theory R P) {n : ℕ}

def _root_.GaussianTensorProducts.Cycle.Wall.skew (n : ℕ) : ℕ := (n + 1) * (n.factorial * 2 ^ n)

def _root_.GaussianTensorProducts.Cycle.narrow (n : ℕ) : ℝ := min (admissibleWindowData₂ n).ε 1 / (100 * Cycle.Wall.skew n ^ 2)

theorem _root_.GaussianTensorProducts.Cycle.narrow_pos (n) : 0 < Cycle.narrow n := by have := (admissibleWindowData₂ n).ε_pos; unfold Cycle.narrow Cycle.Wall.skew; positivity

structure Layer (c : ι → P → Chain n) (Q ε : ι → ℝ) (x top : ι → P → ℝ) (j : ℕ) (E : ι → P → ℝ) : Prop where
  isCut : 𝒯.IsCut c Q x
  wide (i) : 3 * n + big (R i) ≤ Q i
  small (i) : ε i * big (R i) ^ 2 ≤ Cycle.narrow n
  slim : 𝒯.Slim E
  held (i) : ∀ p ∈ 𝒯.good i, 0 < E i p → E i p ≤ (admissibleWindowData₂ n).depth (c i p) (x i p) (top i p) j ∧ ∃ t, (admissibleWindowData₂ n).Deep (c i p) (x i p) (top i p) (ε i) j t ∧
    ∀ l : Fin n, l < j → E i p ≤ opens (c i p) (x i p) (t l) ∧ ∀ k < l, |real (t l) k| ≤ 3 / 2

end GaussianTensorProducts.Theory
