import Gln.GaussianModel.SteinbergForms.FilledFibre.ToricVertices
import Gln.GaussianModel.SteinbergForms.Leaf.Periods

noncomputable section
namespace SteinbergForms.Filling
open Filter Topology
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Shtuka)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {G I : Type} [Group G] [TopologicalSpace G] (𝒰 : Ultrafilter I)

def Wall.abs (l : Wall n) (z : Shtuka Cl n) : ℝ≥0 := if l.side = 0 then z.first l.form else z.second l.form

def Wall.ord (l : Wall n) (z : Shtuka Cl n) : ℝ := -Real.logb ℓ (l.abs z)

structure Proper (𝔸 : I → Set (Roots ℂ_[ℓ])) (x : I → G × Shtuka Cl n) : Prop where
  compact : ∃ C, IsCompact C ∧ ∀ᶠ i in 𝒰, (x i).1 ∈ C
  entry : ∃ r < 1, ∀ᶠ i in 𝒰, ‖(x i).2.entry‖ ≤ r
  base : ∀ᶠ i in 𝒰, (x i).2.base ∈ 𝔸 i

def Avoids (W : Set (Wall n)) (x : I → G × Shtuka Cl n) : Prop := ∀ l ∈ W, ∃ δ > 0, ∀ᶠ i in 𝒰, δ ≤ l.abs (x i).2

end SteinbergForms.Filling
