import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.HeightBound.GeometricStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def EffectiveGramBound : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, cq z ∈ Submodule.span ℚ (cq '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def GPn : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → MatrixTensorSquare₂ g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → LinearModFour y → 2 ≤ B → (∀ k γ, Word A k γ → Bd (B ^ (k + 1)) (y γ)) →
  ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → ∀ φ : MatrixTensorSquare₂ g ℤ →+ MatrixTensorSquare₂ g ℤ,
    (∀ γ, DvdEntries l (φ (y γ))) ∨ Frac K c fun γ => DvdEntries l (φ (y γ))
def EffectiveSpanBound : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (G : Type) [Group G] (σ σ' : G →* Sp g) (A : Set G) (y : MatrixTensorSquare₂ g ℤ) (B : ℝ), 2 ≤ B →
  Bd B y → (∀ a ∈ A, Bd B (σ a).1 ∧ Bd B (σ a)⁻¹.1 ∧ Bd B (σ' a).1 ∧ Bd B (σ' a)⁻¹.1) →
  (∀ k γ, Word A k γ → Bd ((B ^ c) ^ (k + 1)) (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹) ∧ Bd ((B ^ c) ^ (k + 1)) (AdjointTensor (σ γ)) ∧
    Bd ((B ^ c) ^ (k + 1)) (AdjointTensor (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, Word A c (w i)) ∧
    LinearIndependent ℝ (fun i => tR (AdjointTensor (σ (w i)) * y * AdjointTensor (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      tR (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹) ∈ realSpanTensor (Set.range fun i => AdjointTensor (σ (w i)) * y * AdjointTensor (σ' (w i))⁻¹)
def EffectiveTensorFormBound : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ SiegelEffective.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ siegel g, ∃ H : MatrixTensorSquare₂ g ℝ, H.PosDef ∧
  (∀ y z, bT y (thT (cx τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, Bd B (cx τ) → Bd (B ^ 2) H ∧ Bd (B ^ 2) H⁻¹) ∧
  ∀ A B : Mat g ℝ, (fun p : SymplecticIndex g × SymplecticIndex g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * cx τ * B * cx τ * J (Fin g) ℝ).trace
def EffectiveTensorProjectorBound : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ SiegelEffective.E 2 R₀ ∧
  1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, Nor 𝔩 τ → IsProj 𝔩 N v → AdTensorDifference (cx τ) (cx τ) (tR v) = 0 ∧
  (∀ y, bT (y * tR v - tR v * y) (thT (cx τ) (y * tR v - tR v * y)) ≤ 4 * N ^ 2 * bT y (thT (cx τ) y)) ∧
  (∀ B, 1 ≤ B → Bd B (cx τ) → Bd (C * N * B ^ 4) v) ∧ (∀ x, AdTensorDifference x x (tR v) = 0 → x ∈ rs 𝔩.normalizer) ∧
  ∀ (α : Sp g) 𝔩', IsConjugateLieAlgebra (toQ α.1) 𝔩 𝔩' → IsProj 𝔩' N (AdjointTensor α * v * AdjointTensor α⁻¹)
def EffectiveTensorCommutatorBound : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 3 R₀ ∧
  ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → MatrixTensorSquare₂ g ℤ) (B : ℝ), Nor 𝔩 τ → IsProj 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, Bd B (x i)) → LinearIndependent ℝ (fun i => tR (x i)) →
  Stab (AdTensorDifference (cx τ) (cx τ)) (Set.range x) → (∀ y ∈ realSpanTensor (Set.range x), y * tR v = tR v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, DvdEntries l (x i * v - v * x i)) → l ∣ m
def R1n : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, Fam ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, GeneratorsBounded (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, Nor 𝔥 (s false) →
  IsProj 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : MatrixTensorSquare₂ g ℤ), (∀ γ, DvdEntries l (AdjointTensor (ρ true γ * (ρ false γ)⁻¹) * v - v' * AdjointTensor (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def R2n : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  Fam ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → GeneratorsBounded (ρ false) A B → Bd B (adT ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → IsSymplecticLie ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, Nor 𝔥 (s false) →
  IsProj 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, DvdEntries l (adT ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * adT ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def EffectiveNormaliserIdealBound : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 2 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 𝔥 𝔥' (N : ℕ), Fam ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, Adm' 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → Adm' 𝔥' (τ false) → Den (𝔥' : Set (Mat g ℚ)) N →
  Nor 𝔥' (s false) → Small (s false) ((N + 2) ^ c)

end SiegelZilberPink.SiegelHeightBound
