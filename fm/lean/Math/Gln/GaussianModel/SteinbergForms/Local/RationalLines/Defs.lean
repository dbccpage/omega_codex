import Gln.GaussianModel.SteinbergForms.Local.Kummer.Defs
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.SlowlyVaryingMatrices

noncomputable section
namespace SteinbergForms.Local
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J S : Type}

variable (σ J S) in
structure Problem where
  Col : σ → Type
  [fintype : ∀ i, Fintype (Col i)]
  [hasChart : HasChart Col]
  Row : J → σ → Type
  mat : S → ∀ j i, Matrix (Row j i) (Col i) Cl

attribute [instance] Problem.fintype Problem.hasChart

def root (k : ℕ) (y : Roots Cl) : Cl := y ((ℓ : ℚ_[ℓ])⁻¹ ^ k)

variable [Finite J]

variable (K) in
structure IsLine (R : ℝ) (i : ℕ) (a : ℕ → ℝ → Problem σ J (Roots Cl)) (f : ℚ_[ℓ] → ℝ → Problem σ J Unit) : Prop where
  slow : ∀ᶠ k in atTop, ∃ c : Cl, ‖c‖ ^ ℓ ^ k = R ∧ ∀ D j, ∃ m, Sheets.IsSlowLine D m ∧ ∀ y, (a k D).mat y j = m ((root k y - 1) / c)
  graph : ∀ h > 0, ∃ c > 0, ∀ᶠ k in atTop, ∀ u : ℚ_[ℓ], (ℓ : ℝ)⁻¹ ^ k ≤ (ℓ : ℝ)⁻¹ ^ i * ‖u‖ → ‖u‖ ≤ (ℓ : ℝ)⁻¹ ^ i →
    ∀ ε > 0, ∀ᶠ θ in atTop, ∀ D, θ ≤ c * D → ∀ y, ‖y‖ ≤ R → ‖root k y - root k (u • Roots.unity)‖ ≤ (ℓ : ℝ) ^ (-(θ * ‖u‖ / c)) → ∀ Y : J → K.Sub Unit,
      test ((a k D).mat y) Y θ ≤ test ((f u h).mat ()) Y θ + ε
  near : ∀ h > 0, ∀ u ≠ 0, ‖u‖ ≤ (ℓ : ℝ)⁻¹ ^ i → ‖u • (Roots.unity : Roots Cl)‖ < R → ∀ ε > 0, ∀ᶠ θ in atTop, ∃ θ' > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ᶠ D in atTop,
    ∀ y, ‖y - u • Roots.unity‖ ≤ δ → ∀ Y : J → K.Sub Unit, test ((f u (-h)).mat ()) Y θ ≤ test ((a k D).mat y) Y θ' + ε

end SteinbergForms.Local
