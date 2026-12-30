import Gln.ZilberPink.ShimuraEffective.Statement

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective
open ShimuraZilberPink Matrix

variable {n : ℕ} (L : LieLat n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Fr L J₀ → ℂ)

def IsMumfordTateAlgebra (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  IsLeast {U | (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ domain L J₀ U} U

def Over (K : IntermediateField ℚ ℂ) (J : Fin n → ℝ) : Prop :=
  J ∈ dom L J₀ ∧ ∀ x ∈ cone L J₀ θ {J}, ∀ i j, x i / x j ∈ K

def Orbits (M : ℕ) (ζ : ℂ) (κ : ℕ) : Prop :=
  ∀ D K, HasDegreeLeOverPurelyTranscendental D K → ζ ∈ K → ∀ J, Over L J₀ θ K J →
    (∃ γ ∈ lev L J₀ M, ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, |a i| ≤ (κ * D) ^ κ) ∧
      IsMumfordTateAlgebra L J₀ (Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)) (act γ J)) ∧
    ∀ U (φ : Matrix (Fin n) (Fin n) ℚ), IsMumfordTateAlgebra L J₀ U J → (∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)) →
      Over L J₀ θ K (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (κ * D) ^ κ ∧ ∀ a : Fin n → ℤ,
        (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def Galois : Prop := All fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → Fr L J₀ → ℂ), ∃ ζ,
  Model L J₀ θ M (kap s) ζ ∧ Orbits L J₀ θ M ζ (kap s)

end ShimuraEffective
