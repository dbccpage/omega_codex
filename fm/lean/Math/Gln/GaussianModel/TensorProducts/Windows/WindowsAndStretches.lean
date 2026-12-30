import Gln.GaussianModel.TensorProducts.Windows.Defs
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FlagCoordinates

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory
export FormsAsCovers.Boundary.Bars (trace integralVectors₃)

variable {n : ℕ} (c : Chain n) (v : Fin n → Euc (Fin n)) (k : ℕ)

def Sharp (r : ℝ) : Prop := ∀ a, ∀ᵐ x ∂c.fwd.green a r, x ∈ c.fwd.stab r

def cell : Set (Fin n → 𝔸) := {x | x ∈ integralVectors₃ n ∧ ∃ a : Fin n → ℝ, (∀ i, a i ∈ Set.Ico 0 1) ∧ (∀ i : Fin n, k ≤ i → a i = 0) ∧ ∑ i, a i • v i = real x}

def Integral (i : Fin n) (r : ℝ) : Prop := ∀ a : Fin n → ℝ, (∀ l : Fin n, k ≤ l → a l = 0) → ∑ l, a l • v l ∈ trace c r → ∃ m : ℤ, a i = m

def Longer (i : Fin n) (l : ℝ) : Prop := ∃ a b, v i ∈ trace c a ∧ Integral c v k i b ∧ l < (c.fwd.green a b).real (cell v k)

structure Flagged (s D : ℝ) : Prop where
  sharp (r : ℝ) : Sharp c r
  det : |(Matrix.of fun i l => v i l).det - 1| ≤ 1 / 16
  atomic {r : ℝ} : r < s → c.Atomic r
  born : ∃ r < s, ∀ i : Fin n, i < k → v i ∈ trace c r
  before {r : ℝ} (i : Fin n) : r < s → Integral c v k i r
  stretch (i : Fin n) : k ≤ i → ∃ y d, s < y ∧ y < d ∧ (∀ l ≤ i, v l ∈ trace c y) ∧ (∀ l ≥ i, Integral c v (l + 1) l d) ∧
    10 * D ≤ (c.fwd.green y d).real (cell v (i + 1))

end GaussianTensorProducts.Window
