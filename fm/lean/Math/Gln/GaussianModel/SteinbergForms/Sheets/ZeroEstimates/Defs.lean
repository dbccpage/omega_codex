import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields

namespace SteinbergForms.Sheets
open Filter SteinbergRankThree
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum]

def Thick (E : ℝ) (B : Set Cl) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ z : Fin n → Cl, ∀ s, z s ∈ B ∧ (ℓ : ℝ) ^ (-(E * n)) ≤ ∏ t ∈ {s}ᶜ, ‖z s - z t‖

def HarnackProperty (δ : ℝ) (B : Set Cl) (Θ : ℝ) (T : ℝ → Cl → ℝ) : Prop := ∀ ⦃θ ε E ρ : ℝ⦄, 0 < θ → 0 < ε → ε ≤ 1 → δ ≤ E →
  32 * θ * E ≤ ε ^ 2 * δ * Θ → Thick E {z ∈ B | T Θ z ≤ ρ} → ∀ z ∈ B, T θ z ≤ (1 + ε) * ρ

def discOf (Q : ℝ) (k : ℕ) : Set Cl := {z | ‖z - 1‖ ^ ℓ ^ k ≤ Q}

end SteinbergForms.Sheets
