import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.HeightBound.AdmissibleAlgebraStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def FHn : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 2 R₀ ∧
  ∀ y : MatrixTensorSquare₂ g ℝ, ∃ F : SymmetricCoordinateSpace g → MatrixTensorSquare₂ g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ HS g, (AdTensorDifference (SiegelComplexStructureOfCoords w) (SiegelComplexStructureOfCoords w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → Bd B (SiegelComplexStructureOfCoords w) →
    (Bd μ y → Bd (B ^ c * μ) (F w)) ∧ (Bd μ (F w) → Bd (B ^ c * μ) ((AdTensorDifference (SiegelComplexStructureOfCoords w) (SiegelComplexStructureOfCoords w) ^ 2) y))
def EffectiveGroupBoundFirst : Prop := ∀ g c₀, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y Z : ℝ),
  Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (τ₀ false)) → Y ≤ Z → ∃ (v : MatrixTensorSquare₂ g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ Bd (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, Adm' 𝔥 (τ false) ∧ IsProj 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def EffectiveGroupBoundSecond : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 (A : Set G) (B η : ℝ) (v : MatrixTensorSquare₂ g ℤ),
  Fam ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → GeneratorsBounded (ρ false) A B → Bd B v → ∀ τ ∈ 𝒯, Bd B (cx (τ false)) →
  AdTensorDifference (cx (τ false)) (cx (τ false)) (tR v) = 0 → η * B ^ c ≤ 1 → (∀ γ, Word A c γ →
    Bd η ((AdTensorDifference (cx (act (ρ false γ).1 (τ false))) (cx (act (ρ false γ).1 (τ false))) ^ 2) (tR v))) →
  ∀ τ' ∈ 𝒯, AdTensorDifference (cx (τ' false)) (cx (τ' false)) (tR v) = 0
def GNn : Prop := ∀ g c₀, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ),
  Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), Adm' 𝔥 (τ false) ∧
    Den (𝔥 : Set (Mat g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, Nor 𝔥 (τ' false)
def EffectiveOneBranchFirstType : Prop := ∀ g c₀, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ) (α κ : Sp g) b 𝔥 N v
  (K : ℕ), Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (act α.1 (τ₀ false))) → ∀ s ∈ 𝒯, Adm' 𝔥 (s false) →
  IsProj 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ siegel g → (fun j => cond j (act κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (act κ.1 b) → s true ≠ act κ.1 (s false) →
  Small (s false) (Y ^ c) ∨ ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb →
    ∀ v' : MatrixTensorSquare₂ g ℤ, Frac K c fun γ =>
      DvdEntries l (AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹))
def EffectiveOneBranchSecondType : Prop := ∀ g c₀, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ) (α : Sp g) (T : G) 𝔥 N v
  (K : ℕ), Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (act α.1 (τ₀ false))) → ∀ s ∈ 𝒯, Adm' 𝔥 (s false) →
  IsProj 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (act (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → IsSymplecticLie ((ρ false T).1 - 1) →
  Small (s false) (Y ^ c) ∨ ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb →
    Frac K c fun γ => DvdEntries l (adT ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * adT ((ρ false (γ * T * γ⁻¹)).1 - 1))

end SiegelZilberPink.SiegelHeightBound
