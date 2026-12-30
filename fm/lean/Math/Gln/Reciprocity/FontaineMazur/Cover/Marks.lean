import Gln.Reciprocity.FontaineMazur.Cover.FrobeniusElements
import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open MeasureTheory Real Set MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K} {r : ℝ}

variable (K) in
structure Net (r : ℝ) where
  points : Finset K
  round : K → K
  measurable_round : Measurable round
  round_mem : ∀ κ, round κ ∈ points
  dist_le : ∀ κ, dist (round κ) κ ≤ r

def Net.cell (N : Net K r) (κ : K) : Set K := N.round ⁻¹' {κ}

@[simps] def Net.ofFinite [Fintype K] (h : 0 ≤ r) : Net K r := ⟨.univ, id, measurable_id, by simp, by simpa⟩

@[simp] theorem Net.cell_ofFinite [Fintype K] (h : 0 ≤ r) (κ : K) : (Net.ofFinite h).cell κ = {κ} := rfl

structure IsMarks (V : Places P law) (s : Set ℝ) (N : Net K r) (ε : ℝ) (n : ℕ) (h : ℝ) {W : Bundle Λ}
    (M : ℝ → K → W.Sub) : Prop where
  one_le : 1 ≤ h
  val_le : ∀ u ∈ s, ∀ κ ∈ N.points, val (M u κ) ≤ volume.real (N.cell κ) + ε
  span : ∀ u ∈ s, 1 - ε ≤ val (N.points.sup (M u))
  degGE : ∀ u ∈ s, ∀ κ ∈ N.points, (M u κ).DegGE (-(h * exp u))
  dist_le : ∀ u ∈ s, ∀ v ∈ s, |u - v| ≤ h⁻¹ → ∀ κ ∈ N.points, dist (M u κ) (M v κ) ≤ ε
  frobenius : ∀ p, law.Good p → p ≤ n ∨ h ≤ p → ∀ u ∈ s, ∀ g ∈ N.points, ∀ κ ∈ N.points,
    lengthMod (exp u • V.above p (N.cell g)) (M u κ)
      ({κ' ∈ N.points | dist κ' (g * κ) ≤ 4 * r}.sup (M (u + log p))) ≤ ε * (exp u * log p)
  separated : ∀ p, law.Good p → p ≤ n → ∀ u ∈ s, ∀ δ > (0 : ℝ), ∀ Y : W.Lat,
    (∀ κ ∈ N.points, (M u κ).red (δ • P p) ≤ Y) → relVal W.o Y ≤ ε * (δ * log p)

def _root_.FontaineMazurTheory.Ground.HasMarks (G : Ground Λ) (V : Places P law) (s : Set ℝ) : Prop :=
  ∀ r > 0, ∃ N : Net K r, ∀ ε > 0, ∀ n, ∃ (h : ℝ) (M : ℝ → K → G.Sub), IsMarks V s N ε n h M

end FontaineMazurTheory.Cover
