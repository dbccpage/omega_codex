import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.SizeStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def S1n : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ SiegelEffective.E 1 R₀ ∧
  0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), ComparableToWeights c Q χ → Q.PosDef ∧ ComparableToWeights c' Q⁻¹ fun i => (χ i)⁻¹
def S2n : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ SiegelEffective.E 2 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), ComparableToWeights c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def S4n : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ SiegelEffective.E 2 R₀ ∧
  0 < c' ∧ ∀ τ : Pt g, Reduced c τ →
  ComparableToWeights c' (qf τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(cx τ + nil (τ.map im)) i j| ≤ 1
def S5n : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ SiegelEffective.E 5 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), ComparableToWeights c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((intMatrixToReal A)ᵀ * Q * intMatrixToReal A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (intMatrixToReal A)ᵀ * Q ∈ Submodule.span ℝ (intMatrixToReal '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν

end SiegelZilberPink
