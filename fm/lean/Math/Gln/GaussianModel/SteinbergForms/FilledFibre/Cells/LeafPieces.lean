import Gln.GaussianModel.SteinbergForms.Local.ChartDefs
import Gln.GaussianModel.SteinbergForms.Local.BoundedLeafSaturated

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree SteinbergRankThree.Half Filter Set SteinbergForms.Leaf SteinbergForms.Local
variable [SteinbergRankThree.Datum] {n : ℕ} {S α ι : Type}

variable (n) in
def both (u : α → S → Cl) : Subalgebra Cl (S × Shtuka Cl n → Cl) :=
  Algebra.adjoin _ ((range fun a p => u a p.1) ∪ (· ∘ Prod.snd) '' (polyAlg n : Set (Shtuka Cl n → Cl)))

def IsSize (Y : Set S) (u : α → S → Cl) (ρ : S → Shtuka Cl n → ℝ) : Prop :=
  ∀ R < 1, IsAbs (both n u) (Y ×ˢ {z | ‖z.entry‖ ≤ R}) fun p => ρ p.1 p.2

def inner (P : Set (Shtuka Cl n)) (ρ : ι → Shtuka Cl n → ℝ) (r : ι → ℝ) : Set (Shtuka Cl n) := {z ∈ P | ∀ i, ρ i z ≤ r i}

structure Pieces (Y : Set S) (u : α → S → Cl) (P : S → Set (Shtuka Cl n)) (ρ : S → ι → Shtuka Cl n → ℝ) : Prop where
  saturated : Saturated Y u
  card : Nat.card ι + 1 = 2 * n
  nonneg (y i z) : 0 ≤ ρ y i z
  size (i) : IsSize Y u (ρ · i)
  bdd : ∃ R < 1, ∀ y ∈ Y, ∀ z ∈ P y, ‖z.entry‖ ≤ R
  smooth : ∃ j, ∃ c > 0, ∀ y ∈ Y, ∀ z ∈ P y, c ≤ ‖form (.of z.log) j‖
  select : ∃ (J : Type) (_ : Fintype J) (φ : J → S → Shtuka Cl n → ℝ), (∀ j, IsSize Y u (φ j)) ∧ ∀ y ∈ Y,
    P y = {z | (∀ j, φ j y z ≤ 1) ∧ ∀ i, ρ y i z ≤ 1} ∧ ∀ z ∈ P y, ∀ j, φ j y z < 1

end SteinbergForms.Filling.Cells
