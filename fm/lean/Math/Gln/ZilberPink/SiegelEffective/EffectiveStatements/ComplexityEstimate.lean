import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.MumfordTateComplexity.EstimateStatements
set_option autoImplicit false
noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def Z1n : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → Small (U : Set (Matrix ι ι ℚ)) X → Small (perp (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (Nondeg (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, TraceProjectorDenominator (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)
def Z2n : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 2 R₀ ∧
  ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → Small U X → Small U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → Small {x | IsSkewFor E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), Small (U : Set (Matrix ι ι ℚ)) X → Small (U' : Set (Matrix ι ι ℚ)) X →
    Small ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    Small ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ Small (bracketTransporter (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)
def E1n : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), Pol E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, qr P *ᵥ x ∈ W) ∧ (∀ x ∈ W, qr P *ᵥ x = x) ∧
    (∀ x y, om E (qr P *ᵥ x) y = om E x (qr P *ᵥ y)) ∧ P ∈ RationalEndomorphisms J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c
def E3n : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 4 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), IsNormalThetaFunction E J θ → Dom k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  Env J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → Gal E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * zq E * zq a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * zq E * zq a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * zq E * w').trace = z
def E4n : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 3 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), Pol E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → Env J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * zq E * y).trace = (xᵀ * zq E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (zq z) = zq z') ∧
    ∀ (N : ℤ) u, CommEnd J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (zq u) = zq (u + N • m)
def E5n : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelEffective.Big R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 5 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), IsNormalThetaFunction E J θ → Dom k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  Perfect (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, InMumfordTateLieAlgebra J x) → TraceProjectorDenominator (𝔫 : Set (Matrix ι ι ℚ)) q →
  Gal E θ k (fun N u => CommEnd J N u ∧ NormMod (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  Small (RationalEndomorphisms J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, TraceProjectorDenominator (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

end MumfordTateComplexity
